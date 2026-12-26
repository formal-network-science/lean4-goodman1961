module

public import Goodman1961.General.OtherSizes
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Section 5: relationships in a population with random choices

Each individual names `k` others chosen at random, without replacement. The expected numbers of cliques
and of circular relationships, and of their members, their limits for a large population, and a bound for
the expected number of `s + k` person `s` step `k` direction relationships.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ}

namespace Population

/-- Every set of populations is measurable. -/
instance instDiscreteMeasurableSpace {V : Type*} {k : ℕ} :
    DiscreteMeasurableSpace (Population V k) := ⟨fun _ => trivial⟩

lemma names_injective {V : Type*} {k : ℕ} :
    Function.Injective (names : Population V k → V → Finset V) := fun _ _ h => Population.ext h

/-- A finite set of individuals has finitely many populations. -/
instance instFinite {V : Type*} [Finite V] {k : ℕ} : Finite (Population V k) :=
  have := Fintype.ofFinite V
  .of_injective _ names_injective

end Population

/-- The populations with a condition on the names given by each individual are as many as the
choices of the names, one individual at a time. -/
private lemma ncard_setOf_names_mem (B : V → Set (Finset V)) :
    {P : Population V k | ∀ i, P.names i ∈ B i}.ncard =
      ∏ i, {A : Finset V | A ∈ B i ∧ i ∉ A ∧ #A = k}.ncard := by
  classical
  have h : Population.names '' {P : Population V k | ∀ i, P.names i ∈ B i} =
      (Fintype.piFinset fun i => {A : Finset V | A ∈ B i ∧ i ∉ A ∧ #A = k}.toFinset : Set _) := by
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset,
      Set.mem_toFinset]
    constructor
    · rintro ⟨P, hP, rfl⟩ i
      exact ⟨hP i, P.notMem_names i, P.card_names i⟩
    · intro hf
      exact ⟨⟨f, fun i => (hf i).2.1, fun i => (hf i).2.2⟩, fun i => (hf i).1, rfl⟩
  rw [← Set.ncard_image_of_injective _ Population.names_injective, h, Set.ncard_coe_finset,
    Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm

omit [Fintype V] in
/-- The sets of `k` individuals other than `i` in a given set `S`. -/
private lemma ncard_subset (S : Finset V) (i : V) (k : ℕ) :
    {A : Finset V | A ⊆ S ∧ i ∉ A ∧ #A = k}.ncard = (#(S.erase i)).choose k := by
  rw [← Finset.card_powersetCard, ← Set.ncard_coe_finset]
  congr 1
  ext A
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase]
  tauto

private lemma ncard_all (i : V) (k : ℕ) :
    {A : Finset V | A ∈ (Set.univ : Set (Finset V)) ∧ i ∉ A ∧ #A = k}.ncard =
      (Fintype.card V - 1).choose k := by
  have h := ncard_subset (Finset.univ : Finset V) i k
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h
  simpa using h

/-- **Section 5** (`s5:model`). The naming at random is a probability on the populations as soon as
there are `k` other individuals to name. Under it the individuals name independently, each a set of
`k` others chosen uniformly. -/
theorem randomChoices_apply (hk : k < Fintype.card V) :
    IsProbabilityMeasure (randomChoices V k) ∧
      ∀ B : V → Set (Finset V), (randomChoices V k).real {P | ∀ i, P.names i ∈ B i} =
        ∏ i, ({A : Finset V | A ∈ B i ∧ i ∉ A ∧ #A = k}.ncard : ℝ) /
          (Fintype.card V - 1).choose k := by
  have hne : Nonempty (Population V k) := by
    have h : ∀ i : V, ∃ A : Finset V, A ⊆ Finset.univ.erase i ∧ #A = k := fun i =>
      Finset.exists_subset_card_eq (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    choose f hf using h
    exact ⟨⟨f, fun i hi => by simpa using (hf i).1 hi, fun i => (hf i).2⟩⟩
  refine ⟨isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty, fun B => ?_⟩
  have := Fintype.ofFinite (Population V k)
  have hcard : Fintype.card (Population V k) = ∏ _i : V, (Fintype.card V - 1).choose k := by
    have h := ncard_setOf_names_mem (V := V) (k := k) fun _ => Set.univ
    simp only [ncard_all] at h
    rw [← h, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    simp
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hcard,
    ← ncard_setOf_names_mem, measureReal_def, randomChoices, uniformOn_univ,
    Measure.count_apply .of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ← (Set.toFinite _).cast_ncard_eq,
    ENat.toENNReal_coe, ENNReal.toReal_natCast]

/-- The probability that the names given by `i` form one of the sets of `B`, when each individual
names `k` others at random. -/
noncomputable def namesProb (k : ℕ) (i : V) (B : Set (Finset V)) : ℝ :=
  ({A : Finset V | A ∈ B ∧ i ∉ A ∧ #A = k}.ncard : ℝ) / (Fintype.card V - 1).choose k

omit [DecidableEq V] in
lemma choose_card_sub_one_pos (hk : k < Fintype.card V) :
    (0 : ℝ) < (Fintype.card V - 1).choose k := by
  exact_mod_cast Nat.choose_pos (by omega)

/-- The names of `i` are among the individuals of `S` with probability
`C(#(S \ {i}), k) / C(N - 1, k)`. -/
lemma namesProb_subset (S : Finset V) (i : V) :
    namesProb k i {A | A ⊆ S} = ((#(S.erase i)).choose k : ℝ) / (Fintype.card V - 1).choose k := by
  rw [namesProb]
  simp only [Set.mem_ofPred_eq, ncard_subset]

omit [DecidableEq V] in
/-- An individual gives a specified list of `k` others with probability `C(N - 1, k)⁻¹`. -/
lemma namesProb_singleton {A : Finset V} {i : V} (hi : i ∉ A) (hA : #A = k) :
    namesProb k i {A} = ((Fintype.card V - 1).choose k : ℝ)⁻¹ := by
  have h : {B : Finset V | B ∈ ({A} : Set (Finset V)) ∧ i ∉ B ∧ #B = k} = {A} := by
    ext B
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, hi, hA⟩
  rw [namesProb, h]
  simp

/-- The individuals of a set `δ` name independently of one another. -/
lemma randomChoices_real_forall_mem (hk : k < Fintype.card V) (δ : Finset V)
    (B : V → Set (Finset V)) :
    (randomChoices V k).real {P | ∀ i ∈ δ, P.names i ∈ B i} = ∏ i ∈ δ, namesProb k i (B i) := by
  classical
  have h := (randomChoices_apply hk).2 fun i => if i ∈ δ then B i else Set.univ
  have h1 : {P : Population V k | ∀ i, P.names i ∈ if i ∈ δ then B i else Set.univ} =
      {P | ∀ i ∈ δ, P.names i ∈ B i} := by
    ext P
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ δ <;> simp [hi]
  rw [h1] at h
  rw [h, ← Finset.prod_subset (Finset.subset_univ δ)]
  · exact Finset.prod_congr rfl fun i hi => by simp [hi, namesProb]
  · intro i _ hi
    simp only [hi, ite_false, ncard_all]
    exact div_self (choose_card_sub_one_pos hk).ne'

/-- The expected number of the elements of a finite set with a random property is the sum of the
probabilities that they have it. -/
lemma integral_randomChoices_card {ι : Type*} (T : Finset ι) (R : Population V k → ι → Prop)
    [∀ P, DecidablePred (R P)] (hk : k < Fintype.card V) :
    ∫ P, (#(T.filter (R P)) : ℝ) ∂randomChoices V k =
      ∑ a ∈ T, (randomChoices V k).real {P | R P a} := by
  classical
  have := (randomChoices_apply hk).1
  have h : ∀ P : Population V k, (#(T.filter (R P)) : ℝ) =
      ∑ a ∈ T, {P | R P a}.indicator (1 : Population V k → ℝ) P := fun P => by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by simp [Set.indicator_apply]
  simp_rw [h]
  rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
  exact Finset.sum_congr rfl fun a _ => integral_indicator_one .of_discrete

/-- The expected number of relationships is the sum over the sets of `g` individuals of the
probabilities that they form one. -/
private lemma integral_numRelationships (hk : k < Fintype.card V) (s g : ℕ) :
    ∫ P, (P.numRelationships s g : ℝ) ∂randomChoices V k =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard g,
        (randomChoices V k).real {P | P.IsRelationship s A} := by
  classical
  rw [← integral_randomChoices_card _ (fun P A => P.IsRelationship s A) hk]
  refine integral_congr_ae (.of_forall fun P => ?_)
  have h : P.relationships s g =
      ((Finset.univ : Finset V).powersetCard g).filter (P.IsRelationship s) := by
    ext A
    simp [Population.mem_relationships]
  simp only [Population.numRelationships, h]

omit [Fintype V] in
/-- The individuals of a set of `1 + k` form a clique when each of them names all the others. -/
private lemma isRelationship_one_iff {P : Population V k} {A : Finset V} (hA : #A = 1 + k) :
    P.IsRelationship 1 A ↔ ∀ i ∈ A, P.names i ∈ ({A.erase i} : Set (Finset V)) := by
  constructor
  · intro h i hi
    refine Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.2 ⟨h.names_subset le_rfl hi, P.notMem_names i⟩) ?_
    rw [P.card_names, Finset.card_erase_of_mem hi]
    omega
  · intro h i hi
    rw [show (1 : ℕ) = 0 + 1 from rfl, P.within_succ, P.within_zero, zero_add, P.step_one, h i hi,
      ← Finset.insert_eq, Finset.insert_erase hi]

private lemma integral_cliques_aux (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
      (Fintype.card V).choose (k + 1) * (((Fintype.card V - 1).choose k : ℝ) ^ (k + 1))⁻¹ := by
  rw [integral_numRelationships hk]
  have h : ∀ A ∈ (Finset.univ : Finset V).powersetCard (1 + k),
      (randomChoices V k).real {P | P.IsRelationship 1 A} =
        (((Fintype.card V - 1).choose k : ℝ) ^ (k + 1))⁻¹ := by
    intro A hA
    have hA' := (Finset.mem_powersetCard.1 hA).2
    simp_rw [isRelationship_one_iff hA']
    rw [randomChoices_real_forall_mem hk A fun i => {A.erase i}, Finset.prod_congr rfl fun i hi =>
      namesProb_singleton (Finset.notMem_erase i A) (by rw [Finset.card_erase_of_mem hi]; omega),
      Finset.prod_const, hA', add_comm 1 k, inv_pow]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul, add_comm 1 k]

/-- **Section 5** (`s5:cliques`). The expected number of `k + 1` person cliques, in its two forms. -/
theorem integral_cliques (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
        Fintype.card V * (((Fintype.card V - 1).choose k : ℝ) ^ k)⁻¹ / (k + 1) ∧
      ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
        (Fintype.card V).choose (k + 1) * (((Fintype.card V - 1).choose k : ℝ) ^ (k + 1))⁻¹ := by
  refine ⟨?_, integral_cliques_aux hk⟩
  rw [integral_cliques_aux hk]
  have hC := choose_card_sub_one_pos hk
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hn, Nat.add_sub_cancel] at hC ⊢
  have h : ((n + 1 : ℕ) : ℝ) * n.choose k = (n + 1).choose (k + 1) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have h' : ((n + 1).choose (k + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * n.choose k / (k + 1) := by
    rw [h]; field_simp
  rw [h', pow_succ]
  field_simp

/-- The members of the `g` person relationships are `g` times as many as the relationships. -/
private lemma card_members (P : Population V k) (s g : ℕ)
    [DecidablePred fun i : V => ∃ A ∈ P.relationships s g, i ∈ A] :
    #(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships s g, i ∈ A) =
      g * P.numRelationships s g := by
  have h1 := P.mul_numRelationships_add_numOutside s g
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    fun i : V => ∃ A ∈ P.relationships s g, i ∈ A
  have h3 : P.numOutside s g =
      #(Finset.univ.filter fun i : V => ¬∃ A ∈ P.relationships s g, i ∈ A) := by
    rw [Population.numOutside]
    congr 1
    ext i
    simp
  rw [Finset.card_univ] at h2
  omega

/-- **Section 5** (`s5:clique-members`). The expected number of individuals who are members of
`k + 1` person cliques. -/
theorem integral_clique_members (hk : k < Fintype.card V) :
    ∫ P, (#(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships 1 (1 + k), i ∈ A) : ℝ)
        ∂randomChoices V k =
      Fintype.card V * (((Fintype.card V - 1).choose k : ℝ) ^ k)⁻¹ := by
  simp_rw [card_members, Nat.cast_mul]
  rw [integral_const_mul, (integral_cliques hk).1]
  push_cast
  field_simp
  ring

omit [Fintype V] in
/-- When the individuals of `A` name one another by a permutation `ρ`, step `t` from `i` consists
of `ρ ^ t i`. -/
private lemma step_eq_pow {P : Population V 1} {A : Finset V} {ρ : Equiv.Perm V}
    (hρ : ∀ i ∈ A, ρ i ∈ A) (h : ∀ i ∈ A, P.names i = {ρ i}) {i : V} (hi : i ∈ A) (t : ℕ) :
    P.step i t = {(ρ ^ t) i} ∧ (ρ ^ t) i ∈ A := by
  induction t with
  | zero => simp [hi]
  | succ t ih =>
    rw [Population.step, ih.1, Finset.singleton_biUnion, h _ ih.2, pow_succ']
    exact ⟨rfl, hρ _ ih.2⟩

/-- The `s + 1` person circular relationships correspond to the cyclic permutations of `s + 1`
individuals that the individuals follow when they name one another. -/
private lemma numRelationships_circles (hs : 1 ≤ s) (P : Population V 1) :
    P.numRelationships s (s + 1) =
      #((Finset.univ.filter fun ρ : Equiv.Perm V => ρ.cycleType = {s + 1}).filter
        fun ρ => ∀ i ∈ ρ.support, P.names i ∈ ({{ρ i}} : Set (Finset V))) := by
  symm
  refine Finset.card_bij (fun ρ _ => ρ.support) ?_ ?_ ?_
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hρ
    obtain ⟨hρ, hP⟩ := hρ
    have hc : ρ.IsCycle := by rw [← Equiv.Perm.card_cycleType_eq_one, hρ]; simp
    have hcard : #ρ.support = s + 1 := by rw [← ρ.sum_cycleType, hρ]; simp
    have hmap : ∀ i ∈ ρ.support, ρ i ∈ ρ.support := fun i hi => by simpa using hi
    refine Population.mem_relationships.2 ⟨hcard, fun i hi => ?_⟩
    ext j
    rw [P.mem_within]
    constructor
    · rintro ⟨t, -, hj⟩
      obtain ⟨h1, h2⟩ := step_eq_pow hmap hP hi t
      rw [h1, Finset.mem_singleton] at hj
      exact hj ▸ h2
    · intro hj
      obtain ⟨t, ht, rfl⟩ := (hc.sameCycle (Equiv.Perm.mem_support.1 hi)
        (Equiv.Perm.mem_support.1 hj)).exists_pow_eq'
      rw [hc.orderOf, hcard] at ht
      exact ⟨t, by omega, by simp [(step_eq_pow hmap hP hi t).1]⟩
  · intro ρ hρ τ hτ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hρ hτ
    ext i
    by_cases hi : i ∈ ρ.support
    · have := (hρ.2 i hi).symm.trans (hτ.2 i (h ▸ hi))
      simpa using this
    · have hi' : i ∉ τ.support := h ▸ hi
      rw [Equiv.Perm.notMem_support.1 hi, Equiv.Perm.notMem_support.1 hi']
  · intro A hA
    obtain ⟨hcard, hrel⟩ := Population.mem_relationships.1 hA
    choose f hf using fun i => Finset.card_eq_one.1 (P.card_names i)
    have hfA : ∀ i ∈ A, f i ∈ A := fun i hi =>
      hrel.names_subset hs hi (by rw [hf]; exact Finset.mem_singleton_self _)
    have hfne : ∀ i, f i ≠ i := fun i h => P.notMem_names i (by rw [hf, h]; simp)
    have hsurj : Function.Surjective fun i => if i ∈ A then f i else i := by
      intro j
      by_cases hj : j ∈ A
      · obtain ⟨i, hi, hij⟩ := Finset.exists_mem_ne (by omega : 1 < #A) j
        have hj' := hj
        rw [← hrel i hi, P.mem_within] at hj'
        obtain ⟨t, ht, hjt⟩ := hj'
        rcases t with _ | t
        · rw [P.step_zero, Finset.mem_singleton] at hjt
          exact absurd hjt.symm hij
        · obtain ⟨u, hu, hju⟩ := P.mem_step_succ.1 hjt
          have huA : u ∈ A := by
            rw [← hrel i hi]
            exact P.step_subset_within (by omega) i hu
          rw [hf, Finset.mem_singleton] at hju
          exact ⟨u, by simp [huA, hju]⟩
      · exact ⟨j, by simp [hj]⟩
    let ρ : Equiv.Perm V := Equiv.ofBijective _ hsurj.bijective_of_finite
    have hρ : ∀ i, ρ i = if i ∈ A then f i else i := fun i => rfl
    have hsupp : ρ.support = A := by
      ext i
      rw [Equiv.Perm.mem_support, hρ]
      by_cases hi : i ∈ A <;> simp [hi, hfne]
    have hnames : ∀ i ∈ A, P.names i = {ρ i} := fun i hi => by rw [hf, hρ, ite_eq_left hi]
    have hmap : ∀ i ∈ A, ρ i ∈ A := fun i hi => by rw [hρ, ite_eq_left hi]; exact hfA i hi
    have hc : ρ.IsCycle := by
      obtain ⟨i, hi⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
      refine ⟨i, by rwa [← Equiv.Perm.mem_support, hsupp], fun j hj => ?_⟩
      rw [← Equiv.Perm.mem_support, hsupp, ← hrel i hi, P.mem_within] at hj
      obtain ⟨t, -, hj⟩ := hj
      rw [(step_eq_pow hmap hnames hi t).1, Finset.mem_singleton] at hj
      exact ⟨t, by rw [zpow_natCast, hj]⟩
    refine ⟨ρ, ?_, hsupp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff, hsupp]
    exact ⟨by rw [hc.cycleType, hsupp, hcard], hnames⟩

private lemma integral_circles_aux (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
      (Fintype.card V).choose (s + 1) * ((s ! : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1)) := by
  simp_rw [numRelationships_circles hs]
  rw [integral_randomChoices_card _
    (fun P (ρ : Equiv.Perm V) => ∀ i ∈ ρ.support, P.names i ∈ ({{ρ i}} : Set (Finset V)))
    (by omega)]
  have h : ∀ ρ ∈ Finset.univ.filter fun ρ : Equiv.Perm V => ρ.cycleType = {s + 1},
      (randomChoices V 1).real {P | ∀ i ∈ ρ.support, P.names i ∈ ({{ρ i}} : Set (Finset V))} =
        (((Fintype.card V : ℝ) - 1) ^ (s + 1))⁻¹ := by
    intro ρ hρ
    have hcard : #ρ.support = s + 1 := by
      rw [← ρ.sum_cycleType, (Finset.mem_filter.1 hρ).2]; simp
    rw [randomChoices_real_forall_mem (by omega) ρ.support fun i => {{ρ i}},
      Finset.prod_congr rfl fun i hi => namesProb_singleton
        (by simpa [eq_comm] using hi) (Finset.card_singleton _),
      Finset.prod_const, hcard, Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one,
      inv_pow]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hc : #(Finset.univ.filter fun ρ : Equiv.Perm V => ρ.cycleType = {s + 1}) =
      s ! * (Fintype.card V).choose (s + 1) := by
    by_cases hsN : s + 1 ≤ Fintype.card V
    · simpa using Equiv.Perm.card_of_cycleType_singleton (α := V) (by omega : 2 ≤ s + 1) hsN
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro ρ _ hρ
      have := ρ.sum_cycleType_le
      rw [hρ, Multiset.sum_singleton] at this
      exact hsN this
  rw [hc]
  push_cast
  ring

/-- **Section 5** (`s5:circles`). The expected number of `s + 1` person circular relationships, in its three
forms, where `x ^ [s] = x! / (x - s)!`. -/
theorem integral_circles (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
        Fintype.card V * (((Fintype.card V - 2).descFactorial (s - 1) : ℝ) /
          ((Fintype.card V : ℝ) - 1) ^ s) / (s + 1) ∧
      ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
        (Fintype.card V).choose (s + 1) * ((s ! : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1)) ∧
      ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
        ((Fintype.card V).descFactorial (s + 1) : ℝ) /
          (((Fintype.card V : ℝ) - 1) ^ (s + 1) * (s + 1)) := by
  have h3 : ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
      ((Fintype.card V).descFactorial (s + 1) : ℝ) /
        (((Fintype.card V : ℝ) - 1) ^ (s + 1) * (s + 1)) := by
    rw [integral_circles_aux hs hN, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
    push_cast
    field_simp
  refine ⟨?_, integral_circles_aux hs hN, h3⟩
  rw [h3]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨_, (Nat.sub_add_cancel hs).symm⟩
  rw [hn, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
  have h0 : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [h0]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- **Section 5** (`s5:circle-members`). The expected number of individuals who are members of `s + 1` person
circular relationships. -/
theorem integral_circle_members (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (#(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships s (s + 1), i ∈ A) : ℝ)
        ∂randomChoices V 1 =
      ((Fintype.card V).descFactorial (s + 1) : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1) := by
  simp_rw [card_members, Nat.cast_mul]
  rw [integral_const_mul, (integral_circles hs hN).2.2]
  push_cast
  field_simp

/-- The bound for the expected number of relationships tends to zero when `k > 1`: it is at most
`[N C(s + k - 1, k) / C(N - 1, k)] ^ (s + k)`, and `C(N - 1, k)` is of the order of `N ^ k`. -/
private lemma tendsto_bound (hs : 1 ≤ s) (hk : 1 < k) :
    Tendsto (fun N : ℕ => (N.choose (s + k) : ℝ) *
        (((s + k - 1).choose k : ℝ) / (N - 1).choose k) ^ (s + k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n.choose k) atTop (𝓝 0) := by
    refine Asymptotics.IsLittleO.tendsto_div_nhds_zero ?_
    refine Asymptotics.IsLittleO.trans_isTheta ?_ (isTheta_choose k).symm
    have h2 : (fun n : ℕ => (n : ℝ) ^ 1) =o[atTop] fun n : ℕ => (n : ℝ) ^ k :=
      (Asymptotics.isLittleO_pow_pow_atTop_of_lt hk).comp_tendsto tendsto_natCast_atTop_atTop
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h2
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ) * (((s + k - 1).choose k : ℝ) / (N - 1).choose k)) ^
      (s + k)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have := (h1.const_mul ((s + k - 1).choose k : ℝ)).pow (s + k)
    rw [mul_zero, zero_pow (by omega)] at this
    refine this.congr fun n => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h2
  rw [mul_pow]
  gcongr
  exact_mod_cast Nat.choose_le_pow N (s + k)

/-- **Section 5** (`s5:limits`). As `N → ∞`, the expected number of `s + 1` person circular relationships
approaches `1 / (s + 1)`, the expected number of `k + 1` person cliques approaches zero when `k > 1`, and the
expected number of two person cliques approaches `1 / 2`. -/
theorem tendsto_integral_circles_cliques :
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => ∫ P, (P.numRelationships s (s + 1) : ℝ)
        ∂randomChoices (Fin N) 1) atTop (𝓝 (1 / (s + 1)))) ∧
      (∀ k : ℕ, 1 < k → Tendsto (fun N : ℕ => ∫ P, (P.numRelationships 1 (1 + k) : ℝ)
        ∂randomChoices (Fin N) k) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => ∫ P, (P.numRelationships 1 2 : ℝ) ∂randomChoices (Fin N) 1) atTop
        (𝓝 (1 / 2)) := by
  have h1 : ∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => ∫ P, (P.numRelationships s (s + 1) : ℝ)
      ∂randomChoices (Fin N) 1) atTop (𝓝 (1 / (s + 1))) := by
    intro s hs
    have ha : Tendsto (fun N : ℕ => (N.descFactorial (s + 1) : ℝ) / (N : ℝ) ^ (s + 1)) atTop
        (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        positivity)).1 (isEquivalent_descFactorial (s + 1))
    have hb : Tendsto (fun N : ℕ => ((N : ℝ) / (N + (-1))) ^ (s + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_div_add_atTop (-1 : ℝ)).pow (s + 1)
    have hc := (ha.mul hb).div_const ((s : ℝ) + 1)
    rw [mul_one] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [(integral_circles hs (by simpa using hN)).2.2, Fintype.card_fin]
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h0 : (N : ℝ) - 1 ≠ 0 := by linarith
    rw [← sub_eq_add_neg, div_pow]
    field_simp
  refine ⟨h1, fun k hk => ?_, by simpa [one_add_one_eq_two] using h1 1 le_rfl⟩
  refine (tendsto_bound le_rfl hk).congr' ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  rw [(integral_cliques (by simpa using hN)).2, Fintype.card_fin]
  simp [add_comm 1 k]

/-- **Section 5** (`s5:bound`). The expected number of `s + k` person `s` step `k` direction relationships is at
most `C(N, s + k) [C(s + k - 1, k) / C(N - 1, k)] ^ (s + k)`. -/
theorem integral_numRelationships_le (hs : 1 ≤ s) (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships s (s + k) : ℝ) ∂randomChoices V k ≤
      (Fintype.card V).choose (s + k) *
        (((s + k - 1).choose k : ℝ) / (Fintype.card V - 1).choose k) ^ (s + k) := by
  have := (randomChoices_apply hk).1
  rw [integral_numRelationships hk]
  have h : ∀ A ∈ (Finset.univ : Finset V).powersetCard (s + k),
      (randomChoices V k).real {P | P.IsRelationship s A} ≤
        (((s + k - 1).choose k : ℝ) / (Fintype.card V - 1).choose k) ^ (s + k) := by
    intro A hA
    have hA' := (Finset.mem_powersetCard.1 hA).2
    calc (randomChoices V k).real {P | P.IsRelationship s A}
        ≤ (randomChoices V k).real {P | ∀ i ∈ A, P.names i ∈ {B : Finset V | B ⊆ A}} :=
          measureReal_mono fun P hP i hi => Population.IsRelationship.names_subset hP hs hi
      _ = _ := by
          rw [randomChoices_real_forall_mem hk A fun _ => {B | B ⊆ A}, Finset.prod_congr rfl
            fun i hi => by rw [namesProb_subset, Finset.card_erase_of_mem hi, hA'],
            Finset.prod_const, hA']
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- **Section 5** (`s5:bound-limit`). When `k > 1`, this bound approaches zero, and so does the expected number
of `s + k` person `s` step `k` direction relationships. -/
theorem tendsto_integral_numRelationships (hs : 1 ≤ s) (hk : 1 < k) :
    Tendsto (fun N : ℕ => (N.choose (s + k) : ℝ) *
        (((s + k - 1).choose k : ℝ) / (N - 1).choose k) ^ (s + k)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ P, (P.numRelationships s (s + k) : ℝ) ∂randomChoices (Fin N) k) atTop
        (𝓝 0) := by
  refine ⟨tendsto_bound hs hk, squeeze_zero' (.of_forall fun N => integral_nonneg fun P => by
    positivity) ?_ (tendsto_bound hs hk)⟩
  filter_upwards [eventually_gt_atTop k] with N hN
  simpa using integral_numRelationships_le (V := Fin N) hs (by simpa using hN)

end Goodman1961
