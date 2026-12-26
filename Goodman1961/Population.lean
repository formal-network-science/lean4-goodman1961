module

public import Goodman1961.Defs
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Stages, steps and relationships

The combinatorial facts about a population on which the paper's estimators rest:

* the individuals interviewed in `t` stages are those within `t` steps of the initial sample
  (`mem_interviewed_iff`);
* an individual belongs to at most one relationship (`relationships_pairwiseDisjoint`);
* a relationship with `j ≥ 1` individuals in the initial sample is found in a `t` stage sample when
  `t` is at least its number of steps, or when at most `t` of its individuals are outside the sample
  (`subset_interviewed`), since each further stage includes at least one of the missing ones;
* what the data of a `t` stage sample determine (`observed_congr`, `sampledOutside_congr`).
-/

@[expose] public section

open scoped Finset

namespace Goodman1961

lemma geomSum_succ (s k : ℕ) : geomSum (s + 1) k = geomSum s k + k ^ (s + 1) := by
  rw [geomSum, Finset.sum_Icc_succ_top (by omega), ← geomSum]

lemma geomSum_succ' (s k : ℕ) : geomSum (s + 1) k = k * (geomSum s k + 1) := by
  induction s with
  | zero => simp [geomSum]
  | succ s ih =>
    rw [geomSum_succ, ih, pow_succ' k (s + 1), ← mul_add, add_right_comm, ← geomSum_succ, ← ih]

end Goodman1961

namespace Goodman1961.Population

variable {V : Type*} {k : ℕ} (P : Population V k)

section Steps

variable [DecidableEq V]

@[simp] lemma step_zero (i : V) : P.step i 0 = {i} := rfl

lemma mem_step_succ {i j : V} {t : ℕ} :
    j ∈ P.step i (t + 1) ↔ ∃ u ∈ P.step i t, j ∈ P.names u := by
  simp [step]

lemma mem_within {s : ℕ} {i j : V} : j ∈ P.within s i ↔ ∃ t ≤ s, j ∈ P.step i t := by
  simp [within]

lemma self_mem_within (s : ℕ) (i : V) : i ∈ P.within s i :=
  P.mem_within.2 ⟨0, s.zero_le, by simp⟩

lemma step_subset_within {s t : ℕ} (h : t ≤ s) (i : V) : P.step i t ⊆ P.within s i :=
  fun _ hj => P.mem_within.2 ⟨t, h, hj⟩

lemma within_mono {s t : ℕ} (h : s ≤ t) (i : V) : P.within s i ⊆ P.within t i := fun j hj => by
  obtain ⟨u, hu, hj⟩ := P.mem_within.1 hj
  exact P.mem_within.2 ⟨u, hu.trans h, hj⟩

@[simp] lemma within_zero (i : V) : P.within 0 i = {i} := by simp [within]

lemma within_succ (s : ℕ) (i : V) : P.within (s + 1) i = P.within s i ∪ P.step i (s + 1) := by
  rw [within, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]; rfl

/-- Those within `s + 1` steps are those within `s` steps and those they name. -/
lemma within_succ' (s : ℕ) (i : V) :
    P.within (s + 1) i = P.within s i ∪ (P.within s i).biUnion P.names := by
  ext j
  simp only [Finset.mem_union, Finset.mem_biUnion, mem_within]
  constructor
  · rintro ⟨t, ht, hj⟩
    rcases t with _ | t
    · exact .inl ⟨0, s.zero_le, hj⟩
    · obtain ⟨u, hu, hj⟩ := P.mem_step_succ.1 hj
      exact .inr ⟨u, ⟨t, by omega, hu⟩, hj⟩
  · rintro (⟨t, ht, hj⟩ | ⟨u, ⟨t, ht, hu⟩, hj⟩)
    · exact ⟨t, by omega, hj⟩
    · exact ⟨t + 1, by omega, P.mem_step_succ.2 ⟨u, hu, hj⟩⟩

@[simp] lemma step_one (i : V) : P.step i 1 = P.names i := by simp [step]

/-- A set of individuals that contains `i` and everybody named by its members contains everybody
within any number of steps of `i`. -/
lemma within_subset_of_closed {A : Finset V} (hA : ∀ i ∈ A, P.names i ⊆ A) {i : V} (hi : i ∈ A)
    (s : ℕ) : P.within s i ⊆ A := by
  induction s with
  | zero => simpa using hi
  | succ s ih =>
    rw [within_succ']
    exact Finset.union_subset ih (Finset.biUnion_subset.2 fun u hu => hA u (ih hu))

/-- At most `k ^ t` individuals are on step `t`. -/
lemma card_step_le (i : V) (t : ℕ) : #(P.step i t) ≤ k ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc #(P.step i (t + 1)) ≤ ∑ u ∈ P.step i t, #(P.names u) := Finset.card_biUnion_le
      _ = #(P.step i t) * k := by simp [P.card_names]
      _ ≤ k ^ (t + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right k ih

/-- Those within `s` steps are at most `1 + k + ⋯ + k ^ s`. -/
lemma card_within_le (s : ℕ) (i : V) : #(P.within s i) ≤ 1 + geomSum s k := by
  calc #(P.within s i) ≤ ∑ t ∈ Finset.range (s + 1), #(P.step i t) := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range (s + 1), k ^ t := Finset.sum_le_sum fun t _ => P.card_step_le i t
    _ = 1 + geomSum s k := by
      induction s with
      | zero => simp [geomSum]
      | succ s ih =>
        rw [Finset.sum_range_succ, ih, geomSum, geomSum, Finset.sum_Icc_succ_top (by omega),
          add_assoc]

end Steps

section Stages

@[simp] lemma stage_zero (S : Set V) : P.stage S 0 = S := rfl

@[simp] lemma interviewed_zero (S : Set V) : P.interviewed S 0 = S := rfl

lemma stage_succ (S : Set V) (t : ℕ) :
    P.stage S (t + 1) = {j | j ∉ P.interviewed S t ∧ ∃ i ∈ P.stage S t, j ∈ P.names i} := rfl

lemma interviewed_succ (S : Set V) (t : ℕ) :
    P.interviewed S (t + 1) = P.interviewed S t ∪ P.stage S (t + 1) := rfl

lemma stage_subset_interviewed (S : Set V) (t : ℕ) : P.stage S t ⊆ P.interviewed S t := by
  cases t with
  | zero => exact subset_rfl
  | succ t => exact Set.subset_union_right

/-- The individuals interviewed after `t + 1` stages are those interviewed after `t` stages and
those they name. -/
lemma interviewed_succ' (S : Set V) (t : ℕ) :
    P.interviewed S (t + 1) = P.interviewed S t ∪ {j | ∃ i ∈ P.interviewed S t, j ∈ P.names i} := by
  induction t with
  | zero =>
    ext j
    simp only [interviewed_succ, stage_succ, interviewed_zero, stage_zero, Set.mem_union,
      Set.mem_ofPred_eq]
    tauto
  | succ t ih =>
    ext j
    rw [interviewed_succ, stage_succ]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨-, i, hi, hj⟩)
      · exact .inl h
      · exact .inr ⟨i, P.stage_subset_interviewed S _ hi, hj⟩
    · rintro (h | ⟨i, hi, hj⟩)
      · exact .inl h
      · by_cases hj' : j ∈ P.interviewed S (t + 1)
        · exact .inl hj'
        · refine .inr ⟨hj', i, ?_, hj⟩
          rw [interviewed_succ] at hi
          rcases hi with hi | hi
          · exact absurd (by rw [ih]; exact .inr ⟨i, hi, hj⟩) hj'
          · exact hi

lemma interviewed_mono (S : Set V) {s t : ℕ} (h : s ≤ t) : P.interviewed S s ⊆ P.interviewed S t :=
  monotone_nat_of_le_succ (f := P.interviewed S)
    (fun t => by rw [interviewed_succ]; exact Set.subset_union_left) h

/-- The individuals interviewed in a `t` stage sample are those within `t` steps of an individual of
the initial sample. -/
lemma mem_interviewed_iff [DecidableEq V] {S : Set V} {t : ℕ} {j : V} :
    j ∈ P.interviewed S t ↔ ∃ i ∈ S, j ∈ P.within t i := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    simp only [interviewed_succ', within_succ', Set.mem_union, Set.mem_ofPred_eq, ih,
      Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨i, hi, hj⟩ | ⟨u, ⟨i, hi, hu⟩, hj⟩)
      · exact ⟨i, hi, .inl hj⟩
      · exact ⟨i, hi, .inr ⟨u, hu, hj⟩⟩
    · rintro ⟨i, hi, hj | ⟨u, hu, hj⟩⟩
      · exact .inl ⟨i, hi, hj⟩
      · exact .inr ⟨u, ⟨i, hi, hu⟩, hj⟩

end Stages

section Relationships

variable [DecidableEq V] {P} {s g : ℕ} {A : Finset V}

lemma IsRelationship.names_subset (h : P.IsRelationship s A) (hs : 1 ≤ s) {i : V} (hi : i ∈ A) :
    P.names i ⊆ A := by
  conv_rhs => rw [← h i hi]
  exact P.step_one i ▸ P.step_subset_within hs i

/-- Each further stage includes at least one of the individuals of a relationship that are still
missing. -/
lemma IsRelationship.exists_mem_names (h : P.IsRelationship s A) (hs : 1 ≤ s) {B : Finset V}
    (hBA : B ⊆ A) (hB : B.Nonempty) (hne : B ≠ A) : ∃ i ∈ B, ∃ j ∈ P.names i, j ∈ A \ B := by
  by_contra! hcon
  obtain ⟨i, hi⟩ := hB
  refine hne (hBA.antisymm ?_)
  rw [← h i (hBA hi)]
  refine P.within_subset_of_closed (fun u hu v hv => ?_) hi s
  by_contra hvB
  exact hcon u hu v hv (Finset.mem_sdiff.2 ⟨h.names_subset hs (hBA hu) hv, hvB⟩)

variable [Fintype V]

lemma mem_relationships : A ∈ P.relationships s g ↔ #A = g ∧ P.IsRelationship s A := by
  simp [relationships]

/-- An individual belongs to at most one relationship. -/
lemma eq_of_mem_relationships {A B : Finset V} {i : V} (hA : A ∈ P.relationships s g)
    (hB : B ∈ P.relationships s g) (hiA : i ∈ A) (hiB : i ∈ B) : A = B := by
  rw [← (mem_relationships.1 hA).2 i hiA, (mem_relationships.1 hB).2 i hiB]

variable (P s g) in
lemma relationships_pairwiseDisjoint : (P.relationships s g : Set (Finset V)).PairwiseDisjoint id :=
  fun _ hA _ hB hne => Finset.disjoint_left.2 fun _ hiA hiB =>
    hne (eq_of_mem_relationships hA hB hiA hiB)

/-- When an individual of a relationship is interviewed by stage `t`, each of the following stages
includes at least one new individual of the relationship until all are included. -/
lemma min_card_le_ncard_interviewed (h : P.IsRelationship s A) (hs : 1 ≤ s) {S : Set V} {t : ℕ}
    (hne : ((A : Set V) ∩ P.interviewed S t).Nonempty) (u : ℕ) :
    min #A (((A : Set V) ∩ P.interviewed S t).ncard + u) ≤
      ((A : Set V) ∩ P.interviewed S (t + u)).ncard := by
  classical
  induction u with
  | zero => simp
  | succ u ih =>
    set B : Finset V := A.filter (· ∈ P.interviewed S (t + u)) with hB
    have hBc : ((A : Set V) ∩ P.interviewed S (t + u)) = B := by ext; simp [hB]
    have hsub : (A : Set V) ∩ P.interviewed S (t + u) ⊆ (A : Set V) ∩ P.interviewed S (t + u + 1) :=
      Set.inter_subset_inter_right _ (P.interviewed_mono S (t + u).le_succ)
    rw [← add_assoc t]
    by_cases hBA : B = A
    · have : (A : Set V) ∩ P.interviewed S (t + u + 1) = A :=
        Set.Subset.antisymm Set.inter_subset_left (by rw [hBc, hBA] at hsub; exact hsub)
      rw [this, Set.ncard_coe_finset]
      exact min_le_left _ _
    · have hBne : B.Nonempty := by
        obtain ⟨i, hiA, hiS⟩ := hne
        exact ⟨i, by simpa [hB] using ⟨hiA, P.interviewed_mono S (Nat.le_add_right t u) hiS⟩⟩
      obtain ⟨i, hi, j, hj, hjA⟩ := h.exists_mem_names hs (A.filter_subset _) hBne hBA
      have hss : (A : Set V) ∩ P.interviewed S (t + u) ⊂
          (A : Set V) ∩ P.interviewed S (t + u + 1) := by
        refine hsub.ssubset_of_mem_notMem (a := j) ⟨(Finset.mem_sdiff.1 hjA).1, ?_⟩ ?_
        · rw [interviewed_succ']
          exact .inr ⟨i, (Finset.mem_filter.1 hi).2, hj⟩
        · rw [hBc]; exact (Finset.mem_sdiff.1 hjA).2
      have := Set.ncard_lt_ncard hss (Set.toFinite _)
      omega

/-- If `#A - u` individuals or more of a relationship `A` are interviewed by stage `t`, then all of
them are by stage `t + u`. -/
lemma subset_interviewed_add (h : P.IsRelationship s A) (hs : 1 ≤ s) {S : Set V} {t u : ℕ}
    (hne : ((A : Set V) ∩ P.interviewed S t).Nonempty)
    (hu : #A ≤ ((A : Set V) ∩ P.interviewed S t).ncard + u) :
    (A : Set V) ⊆ P.interviewed S (t + u) := by
  have h := min_card_le_ncard_interviewed h hs hne u
  rw [min_eq_left hu, ← Set.ncard_coe_finset A] at h
  exact Set.inter_eq_left.1
    (Set.eq_of_subset_of_ncard_le Set.inter_subset_left h (Set.toFinite _))

/-- A relationship of `g` individuals with at least one individual in the initial sample is found in
a `t` stage sample if `t` is at least its number of steps, or if at most `t` of its individuals are
outside the initial sample. -/
lemma subset_interviewed (hA : A ∈ P.relationships s g) {S : Set V} {t : ℕ}
    (h1 : 1 ≤ ((A : Set V) ∩ S).ncard) (ht : s ≤ t ∨ g ≤ ((A : Set V) ∩ S).ncard + t) :
    (A : Set V) ⊆ P.interviewed S t := by
  classical
  obtain ⟨hg, hrel⟩ := mem_relationships.1 hA
  have hne : ((A : Set V) ∩ S).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  rcases ht with ht | ht
  · obtain ⟨i, hiA, hiS⟩ := hne
    intro j hj
    rw [Finset.mem_coe, ← hrel i hiA] at hj
    exact P.mem_interviewed_iff.2 ⟨i, hiS, P.within_mono ht i hj⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain ⟨i, hiA, hiS⟩ := hne
    have := hrel i hiA
    rw [within_zero] at this
    rw [← this]
    simpa using P.interviewed_mono S t.zero_le hiS
  · have h := subset_interviewed_add hrel hs (S := S) (t := 0) (u := t)
    rw [zero_add, interviewed_zero, hg] at h
    exact h hne ht

/-- In a relationship each individual names `k` others, so it has at least `k + 1` individuals. -/
lemma lt_of_mem_relationships (hA : A ∈ P.relationships s g) (hs : 1 ≤ s) (hne : A.Nonempty) :
    k < g := by
  obtain ⟨hg, hrel⟩ := mem_relationships.1 hA
  obtain ⟨i, hi⟩ := hne
  have := Finset.card_lt_card (Finset.ssubset_iff_of_subset (hrel.names_subset hs hi) |>.2
    ⟨i, hi, P.notMem_names i⟩)
  rwa [P.card_names, hg] at this

variable (P s g) in
/-- The individuals in relationships and the others: `g M + T = N`. -/
lemma mul_numRelationships_add_numOutside :
    g * P.numRelationships s g + P.numOutside s g = Fintype.card V := by
  classical
  have h1 : #((P.relationships s g).biUnion id) = g * P.numRelationships s g := by
    rw [Finset.card_biUnion (P.relationships_pairwiseDisjoint s g)]
    calc ∑ A ∈ P.relationships s g, #(id A) = ∑ _A ∈ P.relationships s g, g :=
          Finset.sum_congr rfl fun A hA => (mem_relationships.1 hA).1
      _ = g * P.numRelationships s g := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, numRelationships]
  have h2 : P.numOutside s g = #((P.relationships s g).biUnion id)ᶜ := by
    rw [numOutside]; congr 1; ext i; simp
  rw [← h1, h2, Finset.card_add_card_compl]

variable (P s g) in
/-- The members of the `g` person relationships are `g` times as many as the relationships. -/
lemma card_filter_exists_mem_relationships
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

end Relationships

section Data

variable [DecidableEq V] {P} {P' : Population V k} {S : Set V} {s g t : ℕ}

omit [DecidableEq V] in
/-- If two populations give the same answers in the interviews of a `t` stage sample of the first,
the same individuals are interviewed in the second. -/
lemma interviewed_congr (h : ∀ i ∈ P.interviewed S t, P.names i = P'.names i) :
    P.interviewed S t = P'.interviewed S t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' := ih fun i hi => h i (P.interviewed_mono S t.le_succ hi)
    rw [interviewed_succ', interviewed_succ', ← h']
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun i => and_congr_right fun hi => by
      rw [h i (P.interviewed_mono S t.le_succ hi)]

lemma within_congr {i : V} (h : ∀ j ∈ P.within s i, P.names j = P'.names j) :
    P.within s i = P'.within s i := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h' := ih fun j hj => h j (P.within_mono s.le_succ i hj)
    rw [within_succ', within_succ', ← h']
    congr 1
    exact Finset.biUnion_congr rfl fun j hj => h j (P.within_mono s.le_succ i hj)

lemma isRelationship_congr {A : Finset V} (h : ∀ j ∈ A, P.names j = P'.names j)
    (hA : P.IsRelationship s A) : P'.IsRelationship s A := fun i hi => by
  rw [← within_congr fun j hj => h j (by rwa [hA i hi] at hj), hA i hi]

omit [DecidableEq V] in
variable (V k) in
/-- `F` is determined by the data of a `t` stage snowball sample: it has the same value for two
populations when the initial samples are the same and all the individuals interviewed give the same
answers. The population `V`, its size included, is known here. -/
def DeterminedByData {α : Type*} (t : ℕ) (F : Population V k → Set V → α) : Prop :=
  ∀ (P P' : Population V k) (S : Set V),
    (∀ i ∈ P.interviewed S t, P.names i = P'.names i) → F P S = F P' S

variable [Fintype V]

/-- The numbers of observed relationships are determined by the data of a `t` stage sample. -/
lemma observed_congr (h : ∀ i ∈ P.interviewed S t, P.names i = P'.names i) (j : ℕ) :
    P.observed s g t S j = P'.observed s g t S j := by
  classical
  have hI := interviewed_congr h
  unfold observed
  congr 1
  ext A
  simp only [Finset.mem_filter, mem_relationships, ← hI]
  refine and_congr_left fun hA => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact isRelationship_congr fun j hj => h j (hA.1 hj)
  · exact isRelationship_congr fun j hj => (h j (hA.1 hj)).symm

/-- Whether an individual of the initial sample is in a relationship of at most `t` steps is
determined by the data of a `t` stage sample, and so is the number `z` of those who are in none. -/
lemma sampledOutside_congr (hst : s ≤ t) (h : ∀ i ∈ P.interviewed S t, P.names i = P'.names i) :
    P.sampledOutside s g S = P'.sampledOutside s g S := by
  classical
  have key : ∀ {Q Q' : Population V k}, (∀ i ∈ Q.interviewed S t, Q.names i = Q'.names i) →
      ∀ i ∈ S, ∀ A ∈ Q.relationships s g, i ∈ A → A ∈ Q'.relationships s g := by
    intro Q Q' h i hi A hA hiA
    obtain ⟨hg, hrel⟩ := mem_relationships.1 hA
    refine mem_relationships.2 ⟨hg, isRelationship_congr (fun j hj => h j ?_) hrel⟩
    rw [← hrel i hiA] at hj
    exact Q.mem_interviewed_iff.2 ⟨i, hi, Q.within_mono hst i hj⟩
  unfold sampledOutside
  congr 1
  ext i
  refine and_congr_right fun hi => ⟨fun hn A hA hiA => ?_, fun hn A hA hiA => ?_⟩
  · refine hn A (key (fun j hj => ?_) i hi A hA hiA) hiA
    rw [← interviewed_congr h] at hj
    exact (h j hj).symm
  · exact hn A (key h i hi A hA hiA) hiA

end Data

end Goodman1961.Population
