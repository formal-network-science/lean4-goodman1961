module

public import Goodman1961.OneStage.Counts

/-!
# Section 6: an initial sample of fixed size

One stage and one name, `s = k = 1`, with an initial sample of `n` individuals drawn at random without
replacement from the `N` individuals of the population. The expected values of `y`, `y₁`, `y₂` and `x₁₁`, the
variance of `y`, and the approximation of their distributions and moments by those of binomial sampling
when `N` is large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {p : I} (P : Population V 1)

/-- The random sample of `n` individuals drawn without replacement: all the sets of `n` individuals are
equally likely. -/
noncomputable def fixedSize (V : Type*) (n : ℕ) : Measure (Set V) := uniformOn {S | S.ncard = n}

section Subsets

variable (F : Finset V)

/-- A sum over all sets of individuals, by the traces on `F` and on its complement. -/
private lemma sum_eq_sum_powerset (h : Finset V → Finset V → ℝ) :
    ∑ s : Finset V, h (s ∩ F) (s \ F) = ∑ B ∈ F.powerset, ∑ C ∈ Fᶜ.powerset, h B C := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun s => (s ∩ F, s \ F)) (fun x => x.1 ∪ x.2) (fun s _ => ?_)
    (fun _ _ => Finset.mem_univ _) (fun s _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, fun i hi => by simpa using (Finset.mem_sdiff.1 hi).2⟩
  · ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : ∀ i ∈ x.1, i ∈ F := fun i hi => hx.1 hi
    have h2 : ∀ i ∈ x.2, i ∉ F := fun i hi => by simpa using hx.2 hi
    refine Prod.ext ?_ ?_
    · ext i; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.1.resolve_right fun h' => h2 i h' h.2, fun h => ⟨.inl h, h1 i h⟩⟩
    · ext i; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.1.resolve_left fun h' => h.2 (h1 i h'), fun h => ⟨.inr h, h2 i h⟩⟩

/-- The probability that the trace on a set of `K` individuals, of a random sample of `n`
individuals out of `N`, is a given set of `c` individuals: `C(N - K, n - c) / C(N, n)`. -/
private noncomputable def traceProb (N n K c : ℕ) : ℝ :=
  (if c ≤ n then ((N - K).choose (n - c) : ℝ) else 0) / N.choose n

omit [DecidableEq V] in
/-- Integrals for a random sample of fixed size are averages over the sets of `n` individuals. -/
private lemma integral_fixedSize (f : Set V → ℝ) :
    ∫ S, f S ∂fixedSize V n =
      (∑ s ∈ Finset.powersetCard n (Finset.univ : Finset V), f s) / (Fintype.card V).choose n := by
  classical
  have h0 : {S : Set V | S.ncard = n} = ((Finset.powersetCard n (Finset.univ : Finset V)).image
      fun s : Finset V => (s : Set V) : Finset (Set V)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro h
      exact ⟨S.toFinset, by rw [← Set.ncard_eq_toFinset_card', h], by simp⟩
    · rintro ⟨s, hs, rfl⟩
      rw [Set.ncard_coe_finset, hs]
  have hinj : Function.Injective fun s : Finset V => (s : Set V) := Finset.coe_injective
  have hfin : IsFiniteMeasure (fixedSize V n) := by
    rw [fixedSize, uniformOn]; infer_instance
  have h1 : ∀ S : Set V, (fixedSize V n).real {S} =
      if S.ncard = n then ((Fintype.card V).choose n : ℝ)⁻¹ else 0 := fun S => by
    have h := uniformOn_apply_finset (s := (Finset.powersetCard n (Finset.univ : Finset V)).image
      fun s : Finset V => (s : Set V)) (t := {S})
    rw [← h0, Finset.coe_singleton, Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
      Finset.card_univ] at h
    rw [measureReal_def, fixedSize, h, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    have h2 : S ∈ (Finset.powersetCard n (Finset.univ : Finset V)).image
        (fun s : Finset V => (s : Set V)) ↔ S.ncard = n := by
      rw [← Finset.mem_coe, ← h0]; rfl
    split_ifs with hS
    · rw [Finset.inter_singleton_of_mem (h2.2 hS)]; simp
    · rw [Finset.inter_singleton_of_notMem fun h => hS (h2.1 h)]; simp
  rw [integral_fintype (integrable_of_finite' f)]
  simp_rw [h1, smul_eq_mul, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_div]
  have h3 : Finset.univ.filter (fun S : Set V => S.ncard = n) =
      (Finset.powersetCard n (Finset.univ : Finset V)).image fun s : Finset V => (s : Set V) := by
    apply Finset.coe_injective
    rw [← h0]; ext S; simp
  rw [h3, Finset.sum_image hinj.injOn]
  exact Finset.sum_congr rfl fun s _ => by rw [div_eq_inv_mul]

/-- For a random sample of fixed size, the expected value of a function of its trace on `F`. -/
private lemma integral_fixedSize_inter {f : Set V → ℝ} (hf : ∀ S, f S = f (S ∩ F)) :
    ∫ S, f S ∂fixedSize V n =
      ∑ B ∈ F.powerset, f B * traceProb (Fintype.card V) n #F #B := by
  have h1 : ∑ s ∈ Finset.powersetCard n (Finset.univ : Finset V), f s = ∑ s : Finset V,
      (fun B C : Finset V => if #B + #C = n then f B else 0) (s ∩ F) (s \ F) := by
    rw [← Finset.univ_filter_card_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.card_inter_add_card_sdiff, Finset.coe_inter, ← hf]
  rw [integral_fixedSize, h1, sum_eq_sum_powerset F fun B C => if #B + #C = n then f B else 0,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [traceProb, mul_div_assoc']
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  split_ifs with h
  · have h2 : (Fᶜ.powerset.filter fun C => #B + #C = n) = Finset.powersetCard (n - #B) Fᶜ := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact and_congr_right fun _ => by omega
    rw [h2, Finset.card_powersetCard, Finset.card_compl]
  · rw [Finset.filter_eq_empty_iff.2 fun C _ => by omega]; simp

/-- For a binomial sample, the expected value of a function of its trace on `F`. -/
private lemma integral_setBernoulli_inter {f : Set V → ℝ} (hf : ∀ S, f S = f (S ∩ F)) :
    ∫ S, f S ∂setBer(Set.univ, p) =
      ∑ B ∈ F.powerset, f B * ((p : ℝ) ^ #B * (1 - p) ^ (#F - #B)) := by
  have h1 : ∀ s : Finset V, (p : ℝ) ^ #s * (1 - p) ^ (Fintype.card V - #s) * f s =
      (fun B C : Finset V => f B * ((p : ℝ) ^ #B * (1 - p) ^ (#F - #B)) *
        ((p : ℝ) ^ #C * (1 - p) ^ (#Fᶜ - #C))) (s ∩ F) (s \ F) := fun s => by
    have h2 : #(s ∩ F) + #(s \ F) = #s := Finset.card_inter_add_card_sdiff _ _
    have h3 : #(s ∩ F) ≤ #F := Finset.card_le_card Finset.inter_subset_right
    have h4 : #(s \ F) ≤ #Fᶜ :=
      Finset.card_le_card fun i hi => by simpa using (Finset.mem_sdiff.1 hi).2
    have h5 : #F + #Fᶜ = Fintype.card V := Finset.card_add_card_compl F
    rw [← h2, show Fintype.card V - (#(s ∩ F) + #(s \ F)) =
      (#F - #(s ∩ F)) + (#Fᶜ - #(s \ F)) by omega, pow_add, pow_add, hf]
    simp only [Finset.coe_inter]
    ring
  rw [integral_setBernoulli_univ, Finset.sum_congr rfl fun s _ => h1 s,
    sum_eq_sum_powerset F fun B C => f B * ((p : ℝ) ^ #B * (1 - p) ^ (#F - #B)) *
      ((p : ℝ) ^ #C * (1 - p) ^ (#Fᶜ - #C))]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

end Subsets

section Moments

open Classical in
/-- The indicator of the event that all the individuals of `A` are in the sample. -/
private noncomputable def ind (A : Finset V) (S : Set V) : ℝ := if (A : Set V) ⊆ S then 1 else 0

omit [Fintype V] [DecidableEq V] in
private lemma ind_of_subset {A : Finset V} {S : Set V} (h : (A : Set V) ⊆ S) : ind A S = 1 :=
  ite_eq_left h

omit [Fintype V] [DecidableEq V] in
private lemma ind_of_not_subset {A : Finset V} {S : Set V} (h : ¬(A : Set V) ⊆ S) : ind A S = 0 :=
  ite_eq_right h

omit [Fintype V] [DecidableEq V] in
private lemma ind_congr {A B : Finset V} {S T : Set V} (h : (A : Set V) ⊆ S ↔ (B : Set V) ⊆ T) :
    ind A S = ind B T := by
  by_cases hA : (A : Set V) ⊆ S
  · rw [ind_of_subset hA, ind_of_subset (h.1 hA)]
  · rw [ind_of_not_subset hA, ind_of_not_subset (mt h.2 hA)]

omit [Fintype V] in
private lemma ind_mul_ind (i j : V) (S : Set V) :
    ind {i} S * ind {j} S = ind ({i, j} : Finset V) S := by
  have h : ((({i, j} : Finset V) : Set V) ⊆ S) ↔ i ∈ S ∧ j ∈ S := by
    rw [Finset.coe_pair, Set.pair_subset_iff]
  have hi : ∀ i : V, (({i} : Finset V) : Set V) ⊆ S ↔ i ∈ S := fun i => by simp
  by_cases h1 : i ∈ S
  · rw [ind_of_subset ((hi i).2 h1), one_mul]
    exact ind_congr (by rw [h, hi]; simp [h1])
  · rw [ind_of_not_subset (mt (hi i).1 h1), zero_mul, ind_of_not_subset (mt h.1 fun h => h1 h.1)]

/-- The probability that all the individuals of `A` are in a random sample of fixed size. -/
private lemma integral_ind (A : Finset V) :
    ∫ S, ind A S ∂fixedSize V n = traceProb (Fintype.card V) n #A #A := by
  rw [integral_fixedSize_inter A fun S =>
    ind_congr (by rw [Set.subset_inter_iff, and_iff_left subset_rfl])]
  rw [Finset.sum_eq_single A]
  · rw [ind_of_subset subset_rfl, one_mul]
  · intro B hB hne
    rw [ind_of_not_subset, zero_mul]
    intro h
    exact hne ((Finset.mem_powerset.1 hB).antisymm (Finset.coe_subset.1 h))
  · simp

private lemma traceProb_one {N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) : traceProb N n 1 1 = n / N := by
  have h0 : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rcases n with _ | n
  · simp [traceProb]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h : ((M + 1 : ℕ) : ℝ) * M.choose n = (M + 1).choose (n + 1) * (n + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M n
    rw [traceProb, ite_eq_left (by omega), div_eq_div_iff h0 h1]
    simp only [Nat.add_sub_cancel]
    linarith

private lemma traceProb_two {N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) :
    traceProb N n 2 2 = n * (n - 1) / (N * (N - 1)) := by
  have h0 : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have h1 : ((M + 2 : ℕ) : ℝ) * ((M + 2 : ℕ) - 1) ≠ 0 := by
    push_cast; rw [show (M : ℝ) + 2 - 1 = M + 1 by ring]; positivity
  rcases n with _ | _ | n
  · simp [traceProb]
  · simp [traceProb]
  · have h : ((M + 1 : ℕ) : ℝ) * M.choose n = (M + 1).choose (n + 1) * (n + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M n
    have h' : ((M + 2 : ℕ) : ℝ) * (M + 1).choose (n + 1) =
        (M + 2).choose (n + 2) * (n + 2 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (M + 1) (n + 1)
    rw [traceProb, ite_eq_left (by omega), div_eq_div_iff h0 h1]
    simp only [Nat.add_sub_cancel]
    push_cast at h h' ⊢
    linear_combination ((M : ℝ) + 2) * h + ((n : ℝ) + 1) * h'

/-- The individuals who enter mutual relationships. -/
private def members : Finset V := Finset.univ.filter fun i : V => ∃ A ∈ P.relationships 1 2, i ∈ A

private lemma card_members_eq : #(members P) = 2 * P.numRelationships 1 2 := (card_members P).1

private lemma y_eq (S : Set V) : P.y S = ((members P : Set V) ∩ S).ncard := by
  rw [Population.y]; congr 1; ext i; simp [members, and_comm]

private lemma y_eq_sum (S : Set V) : (P.y S : ℝ) = ∑ i ∈ members P, ind {i} S := by
  classical
  simp only [ind, Finset.coe_singleton, Set.singleton_subset_iff, Finset.sum_boole, Nat.cast_inj]
  rw [y_eq, ← Set.ncard_coe_finset]
  congr 1; ext i; simp

omit [Fintype V] [DecidableEq V] in
private lemma isFiniteMeasure_fixedSize : IsFiniteMeasure (fixedSize V n) := by
  rw [fixedSize, uniformOn]; infer_instance

omit [DecidableEq V] in
private lemma isProbabilityMeasure_fixedSize (hn : n ≤ Fintype.card V) :
    IsProbabilityMeasure (fixedSize V n) := by
  refine isProbabilityMeasure_uniformOn (Set.toFinite _) ?_
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := n)
    (by simpa using hn)
  exact ⟨s, by simpa using hs⟩

private lemma integral_y (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2) / Fintype.card V := by
  have := isFiniteMeasure_fixedSize (V := V) (n := n)
  simp_rw [y_eq_sum]
  rw [integral_finsetSum _ fun i _ => integrable_of_finite' _]
  simp_rw [integral_ind, Finset.card_singleton, traceProb_one hn hN]
  rw [Finset.sum_const, card_members_eq, nsmul_eq_mul]
  push_cast; ring

private lemma integral_y_sq (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y S : ℝ) ^ 2 ∂fixedSize V n =
      2 * P.numRelationships 1 2 * (n / Fintype.card V + (2 * P.numRelationships 1 2 - 1) *
        (n * (n - 1) / (Fintype.card V * (Fintype.card V - 1)))) := by
  have := isFiniteMeasure_fixedSize (V := V) (n := n)
  simp_rw [y_eq_sum, sq, Finset.sum_mul_sum, ind_mul_ind]
  rw [integral_finsetSum _ fun i _ => integrable_of_finite' _]
  have h : ∀ i ∈ members P, ∫ S, ∑ j ∈ members P, ind ({i, j} : Finset V) S ∂fixedSize V n =
      n / Fintype.card V + (2 * P.numRelationships 1 2 - 1) *
        (n * (n - 1) / (Fintype.card V * (Fintype.card V - 1))) := fun i hi => by
    rw [integral_finsetSum _ fun i _ => integrable_of_finite' _, ← Finset.add_sum_erase _ _ hi]
    congr 1
    · rw [integral_ind, Finset.pair_eq_singleton, Finset.card_singleton, traceProb_one hn hN]
    · rw [Finset.sum_congr rfl fun j hj => by
        rw [integral_ind, Finset.card_pair (Finset.ne_of_mem_erase hj).symm, traceProb_two hn hN],
        Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul, card_members_eq,
        Nat.cast_sub (by rw [← card_members_eq]; exact Finset.card_pos.2 ⟨i, hi⟩)]
      push_cast; rfl
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_members_eq, nsmul_eq_mul]
  push_cast; rfl

/-- The number of mutual relationships observed with both individuals in the sample. -/
private lemma observed_two_eq (S : Set V) :
    (P.observed 1 2 1 S 2 : ℝ) = ∑ A ∈ P.relationships 1 2, ind A S := by
  classical
  simp only [ind, Finset.sum_boole, Nat.cast_inj]
  rw [P.observed_eq (by norm_num) (.inl le_rfl)]
  congr 1
  refine Finset.filter_congr fun A hA => ?_
  have hA2 : (A : Set V).ncard = 2 := by
    rw [Set.ncard_coe_finset]; exact (Population.mem_relationships.1 hA).1
  constructor
  · intro h
    rw [← Set.inter_eq_left]
    exact Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [h, hA2]) (Set.toFinite _)
  · intro h; rw [Set.inter_eq_left.2 h, hA2]

private lemma integral_y₂ (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y₂ S : ℝ) ∂fixedSize V n = 2 * (P.numRelationships 1 2 *
      (n * (n - 1) / (Fintype.card V * (Fintype.card V - 1)))) := by
  have := isFiniteMeasure_fixedSize (V := V) (n := n)
  have h : ∀ S, (P.y₂ S : ℝ) = 2 * ∑ A ∈ P.relationships 1 2, ind A S := fun S => by
    rw [(counts P S).2.1, Nat.cast_mul, observed_two_eq]; rfl
  simp_rw [h]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_of_finite' _]
  rw [Finset.sum_congr rfl fun A hA => by
    rw [integral_ind, (Population.mem_relationships.1 hA).1, traceProb_two hn hN]]
  rw [Finset.sum_const, nsmul_eq_mul, Population.numRelationships]

end Moments

/-- **Section 6** (`s6:y`). The variable `y` has a hypergeometric distribution, with expected value
`n 2 M₁₁ / N` and variance `n (2 M₁₁ / N) (1 - 2 M₁₁ / N) (N - n) / (N - 1)`. -/
theorem fixedSize_y (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    (∀ a : ℕ, (fixedSize V n).real {S | P.y S = a} =
      ((2 * P.numRelationships 1 2).choose a : ℝ) *
        (if a ≤ n then ((Fintype.card V - 2 * P.numRelationships 1 2).choose (n - a) : ℝ) else 0) /
        (Fintype.card V).choose n) ∧
    ∫ S, (P.y S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2) / Fintype.card V ∧
    Var[fun S => (P.y S : ℝ); fixedSize V n] =
      n * (2 * P.numRelationships 1 2 / Fintype.card V) *
        (1 - 2 * P.numRelationships 1 2 / Fintype.card V) *
        (((Fintype.card V : ℝ) - n) / (Fintype.card V - 1)) := by
  have := isProbabilityMeasure_fixedSize hn
  refine ⟨fun a => ?_, integral_y P hn hN, ?_⟩
  · have h1 : (fixedSize V n).real {S | P.y S = a} =
        ∫ S, (if P.y S = a then 1 else 0 : ℝ) ∂fixedSize V n := by
      rw [← integral_indicator_one .of_discrete]
      congr 1; ext S; simp [Set.indicator_apply]
    rw [h1, integral_fixedSize_inter (members P) fun S => by
      rw [y_eq, y_eq, ← Set.inter_assoc, Set.inter_right_comm, Set.inter_self]]
    have h2 : ∀ B ∈ (members P).powerset, P.y (B : Set V) = #B := fun B hB => by
      rw [y_eq, Set.inter_eq_right.2 (Finset.coe_subset.2 (Finset.mem_powerset.1 hB)),
        Set.ncard_coe_finset]
    rw [Finset.sum_congr rfl fun B hB => by rw [h2 B hB, ite_mul, one_mul, zero_mul],
      ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
      Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.1 hB).2],
      Finset.sum_const, Finset.card_powersetCard, card_members_eq, nsmul_eq_mul, traceProb,
      mul_div_assoc]
  · rw [variance_eq_sub (memLp_two_of_finite _)]
    simp only [Pi.pow_apply]
    rw [integral_y_sq P hn hN, integral_y P hn hN]
    have h1 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
    have h2 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
      linarith
    field_simp
    ring

/-- **Section 6** (`s6:binomial-y`). For binomial sampling, the expected value and the variance of `y` are
`2 M₁₁ p` and `2 M₁₁ p q`. If `n / N = p`, the expected values of the two sampling models are identical. -/
theorem fixedSize_y_binomial (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) = 2 * P.numRelationships 1 2 * p ∧
    Var[fun S => (P.y S : ℝ); setBer(Set.univ, p)] = 2 * P.numRelationships 1 2 * p * (1 - p) ∧
    ((n : ℝ) / Fintype.card V = p →
      ∫ S, (P.y S : ℝ) ∂fixedSize V n = ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p)) := by
  obtain ⟨h1, h2, -⟩ := hasLaw_y (p := p) P
  refine ⟨h2, ?_, fun h => ?_⟩
  · rw [Population.variance_natCast p h1]; push_cast; ring
  · rw [h2, integral_y P hn hN, ← h]; ring

/-- **Section 6** (`s6:means`). The expected values of `y₁`, `y₂` and `x₁₁`. -/
theorem fixedSize_means (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y₁ S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2 / Fintype.card V) *
        (((Fintype.card V : ℝ) - n) / (Fintype.card V - 1)) ∧
      ∫ S, (P.y₂ S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2 / Fintype.card V) *
        (((n : ℝ) - 1) / (Fintype.card V - 1)) ∧
      ∫ S, (P.observedAtLeast 1 2 1 1 S : ℝ) ∂fixedSize V n =
        n * (P.numRelationships 1 2 / Fintype.card V) *
          ((2 * (Fintype.card V : ℝ) - n - 1) / (Fintype.card V - 1)) := by
  have := isProbabilityMeasure_fixedSize hn
  have h1 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have h2 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
    linarith
  have h3 : ∀ S, (P.y₁ S : ℝ) = P.y S - P.y₂ S := fun S => by
    rw [(counts P S).1]; push_cast; ring
  have h4 : ∀ S, (P.observedAtLeast 1 2 1 1 S : ℝ) = P.y S - P.y₂ S / 2 := fun S => by
    rw [(counts P S).2.2.2, (counts P S).1, (counts P S).2.1, (counts P S).2.2.1]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [h3]
    rw [integral_sub (integrable_of_finite' _) (integrable_of_finite' _), integral_y P hn hN,
      integral_y₂ P hn hN]
    field_simp
    ring
  · rw [integral_y₂ P hn hN]
    field_simp
  · simp_rw [h4]
    rw [integral_sub (integrable_of_finite' _) (integrable_of_finite' _), integral_div,
      integral_y P hn hN, integral_y₂ P hn hN]
    field_simp
    ring

section Limits

open scoped Nat

/-- The probability of a trace in terms of descending factorials `x ^ [i] = x! / (x - i)!`:
`n ^ [c] (N - n) ^ [K - c] / N ^ [K]`. -/
private lemma traceProb_eq {N K c : ℕ} (hn : n ≤ N) (hK : K ≤ N) (hc : c ≤ K) :
    traceProb N n K c = (n.descFactorial c : ℝ) * (N - n).descFactorial (K - c) /
      N.descFactorial K := by
  have h0 : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have h1 : (N.descFactorial K : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hK).ne'
  rw [traceProb]
  split_ifs with h
  · by_cases h2 : K - c ≤ N - n
    · rw [div_eq_div_iff h0 h1]
      have e1 := Nat.choose_mul_factorial_mul_factorial (show n - c ≤ N - K by omega)
      have e2 := Nat.factorial_mul_descFactorial hK
      have e3 := Nat.factorial_mul_descFactorial h
      have e4 := Nat.factorial_mul_descFactorial h2
      have e5 := Nat.choose_mul_factorial_mul_factorial hn
      rw [show N - K - (n - c) = N - n - (K - c) by omega] at e1
      have h3 : ((n - c)! * (N - n - (K - c))! : ℝ) ≠ 0 := by positivity
      refine mul_left_cancel₀ h3 ?_
      have e6 : (n - c)! * (N - n - (K - c))! * ((N - K).choose (n - c) * N.descFactorial K) =
          (n - c)! * (N - n - (K - c))! *
            (n.descFactorial c * (N - n).descFactorial (K - c) * N.choose n) := by
        calc _ = ((N - K).choose (n - c) * (n - c)! * (N - n - (K - c))!) * N.descFactorial K := by
              ring
          _ = N.choose n * n ! * (N - n)! := by rw [e1, e2, e5]
          _ = _ := by rw [← e3, ← e4]; ring
      exact_mod_cast e6
    · rw [Nat.choose_eq_zero_of_lt (by omega),
        Nat.descFactorial_eq_zero_iff_lt.2 (by omega : N - n < K - c)]
      simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : n < c)]; simp

private lemma tendsto_descFactorial_div {ι : Type*} {l : Filter ι} {N a : ι → ℕ} {α : ℝ}
    (hN : Tendsto N l atTop) (ha : Tendsto (fun j => (a j : ℝ) / N j) l (𝓝 α)) (c : ℕ) :
    Tendsto (fun j => ((a j).descFactorial c : ℝ) / (N j : ℝ) ^ c) l (𝓝 (α ^ c)) := by
  induction c with
  | zero => simpa using tendsto_const_nhds (x := (1 : ℝ)) (f := l)
  | succ c ih =>
    have h1 : Tendsto (fun j => ((a j - c : ℕ) : ℝ) / N j) l (𝓝 α) := by
      have h2 : Tendsto (fun j => (a j : ℝ) / N j - c / N j) l (𝓝 (α - 0)) :=
        ha.sub ((tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp hN)
      rw [sub_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 ha (fun j => ?_) fun j => ?_
      · change (a j : ℝ) / N j - c / N j ≤ ((a j - c : ℕ) : ℝ) / N j
        rw [← sub_div]
        gcongr
        rw [sub_le_iff_le_add]
        exact_mod_cast le_tsub_add
      · change ((a j - c : ℕ) : ℝ) / N j ≤ (a j : ℝ) / N j
        gcongr
        exact Nat.sub_le _ _
    rw [pow_succ']
    refine (h1.mul ih).congr fun j => ?_
    rw [Nat.descFactorial_succ, pow_succ', Nat.cast_mul, div_mul_div_comm]

/-- When `N → ∞` and `n / N → p`, the probability of a trace approaches its value for binomial
sampling. -/
private lemma tendsto_traceProb {N n : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hn : ∀ j, n j ≤ N j)
    (hp : Tendsto (fun j => (n j : ℝ) / N j) atTop (𝓝 p)) {K c : ℕ} (hc : c ≤ K) :
    Tendsto (fun j => traceProb (N j) (n j) K c) atTop
      (𝓝 ((p : ℝ) ^ c * (1 - p) ^ (K - c))) := by
  have hN0 : ∀ᶠ j in atTop, (N j : ℝ) ≠ 0 := by
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    exact_mod_cast (by omega : N j ≠ 0)
  have h1 : Tendsto (fun j => ((N j - n j : ℕ) : ℝ) / N j) atTop (𝓝 (1 - p)) := by
    refine (tendsto_const_nhds.sub hp).congr' ?_
    filter_upwards [hN0] with j hj
    rw [Nat.cast_sub (hn j), sub_div, div_self hj]
  have h2 : Tendsto (fun j => (N j : ℝ) / N j) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN0] with j hj
    rw [div_self hj]
  have h3 := ((tendsto_descFactorial_div hN hp c).mul
    (tendsto_descFactorial_div hN h1 (K - c))).div (tendsto_descFactorial_div hN h2 K) (by simp)
  rw [one_pow, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hN0, hN.eventually_ge_atTop K] with j hj hK
  rw [Pi.div_apply, traceProb_eq (hn j) hK hc, div_mul_div_comm, ← pow_add,
    Nat.add_sub_cancel' hc, div_div_div_cancel_right₀ (pow_ne_zero _ hj)]

/-- The possible values of `(w₁₁₂, w₁₁₁)` when there are `M` mutual relationships. -/
private def countPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter fun x => x.1 + x.2 ≤ M

private lemma observed_mem_countPairs (S : Set V) :
    (P.observed 1 2 1 S 2, P.observed 1 2 1 S 1) ∈ countPairs (P.numRelationships 1 2) := by
  have h : P.observed 1 2 1 S 2 + P.observed 1 2 1 S 1 ≤ P.numRelationships 1 2 := by
    classical
    rw [P.observed_eq (by norm_num) (.inl le_rfl), P.observed_eq le_rfl (.inl le_rfl),
      ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · exact Finset.disjoint_filter.2 fun A _ h => by omega
  simp only [countPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma observed_inter_members (S : Set V) {d : ℕ} (hd : 1 ≤ d) :
    P.observed 1 2 1 S d = P.observed 1 2 1 (S ∩ members P) d := by
  classical
  rw [P.observed_eq hd (.inl le_rfl), P.observed_eq hd (.inl le_rfl)]
  congr 1
  refine Finset.filter_congr fun A hA => ?_
  have h : (A : Set V) ⊆ members P := fun i hi => by
    simp only [members, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨A, hA, hi⟩
  rw [Set.inter_comm S, ← Set.inter_assoc, Set.inter_eq_left.2 h]

/-- The number of sets of members of the mutual relationships that contain both individuals of `x.1`
relationships and one individual only of `x.2` relationships. -/
private noncomputable def numTraces (x : ℕ × ℕ) : ℕ :=
  #((members P).powerset.filter fun B : Finset V =>
    (P.observed 1 2 1 B 2, P.observed 1 2 1 B 1) = x)

/-- If the probability of a trace of the sample on the members of the mutual relationships depends
only on the number of individuals in the trace, the expected value of a function of `(y₁, y₂)` is a
sum over the possible numbers of relationships with two and with one individual in the sample. -/
private lemma integral_eq_sum_countPairs {μ : Measure (Set V)} {W : ℕ → ℝ}
    (hW : ∀ g : Set V → ℝ, (∀ S, g S = g (S ∩ members P)) →
      ∫ S, g S ∂μ = ∑ B ∈ (members P).powerset, g B * W #B) (f : ℕ → ℕ → ℝ) :
    ∫ S, f (P.y₁ S) (P.y₂ S) ∂μ = ∑ x ∈ countPairs (P.numRelationships 1 2),
      f x.2 (2 * x.1) * numTraces P x * W (2 * x.1 + x.2) := by
  have h1 : ∀ S : Set V, f (P.y₁ S) (P.y₂ S) =
      f (P.observed 1 2 1 S 1) (2 * P.observed 1 2 1 S 2) := fun S => by
    rw [(counts P S).2.1, (counts P S).2.2.1]
  simp_rw [h1]
  rw [hW _ fun S => by
    rw [← observed_inter_members P S le_rfl, ← observed_inter_members P S (by norm_num)]]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun B : Finset V => (P.observed 1 2 1 B 2, P.observed 1 2 1 B 1))
    (t := countPairs (P.numRelationships 1 2)) fun B _ => observed_mem_countPairs P B]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [numTraces, mul_right_comm, mul_comm (_ * _) (Nat.cast _), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨hB', rfl⟩ := Finset.mem_filter.1 hB
  have h2 : #B = 2 * P.observed 1 2 1 B 2 + P.observed 1 2 1 B 1 := by
    have h3 : P.y (B : Set V) = #B := by
      rw [y_eq, Set.inter_eq_right.2 (Finset.coe_subset.2 (Finset.mem_powerset.1 hB')),
        Set.ncard_coe_finset]
    rw [← h3, (counts P _).1, (counts P _).2.1, (counts P _).2.2.1, add_comm]
  rw [h2]

/-- The numbers of traces with given numbers of relationships depend only on the number `M₁₁` of
mutual relationships. -/
private lemma exists_numTraces (M : ℕ) : ∃ κ : ℕ × ℕ → ℝ, ∀ (N : ℕ) (Q : Population (Fin N) 1),
    Q.numRelationships 1 2 = M → ∀ x ∈ countPairs M, (numTraces Q x : ℝ) = κ x := by
  let r : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x => (M ! : ℝ) / (x.1 ! * x.2 ! * (M - (x.1 + x.2))!) * ((r : ℝ) ^ 2) ^ x.1 *
    (2 * r * (1 - r)) ^ x.2 * ((1 - (r : ℝ)) ^ 2) ^ (M - (x.1 + x.2)) / (1 / 2) ^ (2 * M),
    fun N Q hQ x hx => ?_⟩
  have hx' : x.1 + x.2 ≤ M := (Finset.mem_filter.1 hx).2
  have h1 := trinomial (p := r) Q x.1 x.2 (hQ ▸ hx')
  rw [hQ] at h1
  rw [eq_div_iff (by positivity), ← h1]
  let f : ℕ → ℕ → ℝ := fun a b => if b = 2 * x.1 ∧ a = x.2 then 1 else 0
  have h2 : setBer(Set.univ, r).real {S | Q.y₂ S = 2 * x.1 ∧ Q.y₁ S = x.2} =
      ∫ S, f (Q.y₁ S) (Q.y₂ S) ∂setBer(Set.univ, r) := by
    rw [← integral_indicator_one .of_discrete]
    congr 1; ext S; simp [f, Set.indicator_apply]
  rw [h2, integral_eq_sum_countPairs Q (W := fun c => (r : ℝ) ^ c * (1 - r) ^ (2 * M - c))
    fun g hg => by rw [integral_setBernoulli_inter _ hg, card_members_eq, hQ]]
  rw [hQ, Finset.sum_eq_single_of_mem x hx]
  · have hr : (1 : ℝ) - r = 1 / 2 := by norm_num [r]
    have hr' : (r : ℝ) = 1 / 2 := rfl
    rw [hr, hr', ← pow_add, Nat.add_sub_cancel' (by omega)]
    simp [f]
  · intro y _ hy
    simp only [f]
    rw [ite_eq_right, zero_mul, zero_mul]
    rintro ⟨h3, h4⟩
    exact hy (Prod.ext (by omega) h4)

end Limits

/-- **Section 6** (`s6:limits`). Let the population size `N` tend to infinity, with `n / N → p` (or `n / N = p`)
and `M₁₁` fixed. The expected value of any function of `(w₁₁₁, w₁₁₂) = (y₁, y₂ / 2)` for a sample of `n`
individuals approaches its expected value for binomial sampling. The latter depends on `M₁₁` and `p`
only. -/
theorem fixedSize_tendsto {M : ℕ} {N n : ℕ → ℕ} (Q : ∀ j, Population (Fin (N j)) 1)
    (hM : ∀ j, (Q j).numRelationships 1 2 = M) (hN : Tendsto N atTop atTop) (hn : ∀ j, n j ≤ N j)
    (hp : Tendsto (fun j => (n j : ℝ) / N j) atTop (𝓝 p)) (f : ℕ → ℕ → ℝ) :
    ∃ c : ℝ, (∀ j, ∫ S, f ((Q j).y₁ S) ((Q j).y₂ S) ∂setBer(Set.univ, p) = c) ∧
      Tendsto (fun j => ∫ S, f ((Q j).y₁ S) ((Q j).y₂ S) ∂fixedSize (Fin (N j)) (n j)) atTop (𝓝 c) := by
  obtain ⟨κ, hκ⟩ := exists_numTraces M
  refine ⟨∑ x ∈ countPairs M, f x.2 (2 * x.1) * κ x *
    ((p : ℝ) ^ (2 * x.1 + x.2) * (1 - p) ^ (2 * M - (2 * x.1 + x.2))), fun j => ?_, ?_⟩
  · rw [integral_eq_sum_countPairs (Q j) (W := fun c => (p : ℝ) ^ c * (1 - p) ^ (2 * M - c))
      fun g hg => by rw [integral_setBernoulli_inter _ hg, card_members_eq, hM]]
    rw [hM]
    exact Finset.sum_congr rfl fun x hx => by rw [hκ _ (Q j) (hM j) x hx]
  · have h1 : ∀ j, ∫ S, f ((Q j).y₁ S) ((Q j).y₂ S) ∂fixedSize (Fin (N j)) (n j) =
        ∑ x ∈ countPairs M, f x.2 (2 * x.1) * κ x *
          traceProb (N j) (n j) (2 * M) (2 * x.1 + x.2) := fun j => by
      rw [integral_eq_sum_countPairs (Q j) (W := traceProb (N j) (n j) (2 * M))
        fun g hg => by rw [integral_fixedSize_inter _ hg, card_members_eq, hM, Fintype.card_fin]]
      rw [hM]
      exact Finset.sum_congr rfl fun x hx => by rw [hκ _ (Q j) (hM j) x hx]
    simp_rw [h1]
    refine tendsto_finsetSum _ fun x hx => (tendsto_traceProb hN hn hp ?_).const_mul _
    have := (Finset.mem_filter.1 hx).2
    omega

/-- **Section 6** (`s6:limits-explicit`). In the situation of `fixedSize_tendsto`, the variances of `y`, `y₁`, `y₂`
and `x₁₁` approach those of binomial sampling, and so do their probability distributions and all their
moments. -/
theorem fixedSize_tendsto_explicit {M : ℕ} {N n : ℕ → ℕ} (Q : ∀ j, Population (Fin (N j)) 1)
    (hM : ∀ j, (Q j).numRelationships 1 2 = M) (hN : Tendsto N atTop atTop) (hn : ∀ j, n j ≤ N j)
    (hp : Tendsto (fun j => (n j : ℝ) / N j) atTop (𝓝 p))
    (X : ∀ j, Set (Fin (N j)) → ℕ)
    (hX : X = (fun j => (Q j).y) ∨ X = (fun j => (Q j).y₁) ∨ X = (fun j => (Q j).y₂) ∨
      X = fun j => (Q j).observedAtLeast 1 2 1 1) :
    Tendsto (fun j => Var[fun S => (X j S : ℝ); fixedSize (Fin (N j)) (n j)] -
        Var[fun S => (X j S : ℝ); setBer(Set.univ, p)]) atTop (𝓝 0) ∧
      (∀ a : ℕ, Tendsto (fun j => (fixedSize (Fin (N j)) (n j)).real {S | X j S = a} -
        setBer(Set.univ, p).real {S | X j S = a}) atTop (𝓝 0)) ∧
      ∀ r : ℕ, Tendsto (fun j => ∫ S, (X j S : ℝ) ^ r ∂fixedSize (Fin (N j)) (n j) -
        ∫ S, (X j S : ℝ) ^ r ∂setBer(Set.univ, p)) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℕ, ∀ j S, X j S = g ((Q j).y₁ S) ((Q j).y₂ S) := by
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨fun a b => a + b, fun j S => (counts (Q j) S).1⟩
    · exact ⟨fun a _ => a, fun j S => rfl⟩
    · exact ⟨fun _ b => b, fun j S => rfl⟩
    · refine ⟨fun a b => b / 2 + a, fun j S => ?_⟩
      change (Q j).observedAtLeast 1 2 1 1 S = (Q j).y₂ S / 2 + (Q j).y₁ S
      rw [(counts (Q j) S).2.2.2, (counts (Q j) S).2.1, (counts (Q j) S).2.2.1]
      simp
  have key : ∀ h : ℕ → ℝ, ∃ c : ℝ, (∀ j, ∫ S, h (X j S) ∂setBer(Set.univ, p) = c) ∧
      Tendsto (fun j => ∫ S, h (X j S) ∂fixedSize (Fin (N j)) (n j)) atTop (𝓝 c) := fun h => by
    simpa only [hg] using fixedSize_tendsto Q hM hN hn hp fun a b => h (g a b)
  have hmom : ∀ r : ℕ, Tendsto (fun j => ∫ S, (X j S : ℝ) ^ r ∂fixedSize (Fin (N j)) (n j) -
      ∫ S, (X j S : ℝ) ^ r ∂setBer(Set.univ, p)) atTop (𝓝 0) := fun r => by
    obtain ⟨c, h1, h2⟩ := key fun x => (x : ℝ) ^ r
    simpa [h1] using h2.sub_const c
  refine ⟨?_, fun a => ?_, hmom⟩
  · obtain ⟨c, h1, h2⟩ := key fun x => (x : ℝ)
    obtain ⟨d, h3, h4⟩ := key fun x => (x : ℝ) ^ 2
    have h5 := (h4.sub (h2.pow 2)).sub_const (d - c ^ 2)
    rw [sub_self] at h5
    refine h5.congr fun j => ?_
    have := isProbabilityMeasure_fixedSize (V := Fin (N j)) (n := n j) (by simpa using hn j)
    rw [variance_eq_sub (memLp_two_of_finite _), variance_eq_sub (memLp_two_of_finite _)]
    simp only [Pi.pow_apply, h1, h3]
  · obtain ⟨c, h1, h2⟩ := key fun x => if x = a then 1 else 0
    have h3 : ∀ (j : ℕ) (μ : Measure (Set (Fin (N j)))), μ.real {S | X j S = a} =
        ∫ S, (if X j S = a then 1 else 0 : ℝ) ∂μ := fun j μ => by
      rw [← integral_indicator_one .of_discrete]
      congr 1; ext S; simp [Set.indicator_apply]
    simp_rw [h3, h1]
    simpa using h2.sub_const c

end Goodman1961
