module

public import Goodman1961.General.Estimators
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Section 4: relationships of `g` persons and `t` steps, and ranked lists

The number `M_{tkg}` of `g` person `t` step `k` direction relationships is estimated from an `s`
stage `k` name snowball sample with the relationships that have `d = max 1 (g - s)` or more
individuals in the initial sample, or one or more when `t ≤ s`. When the individuals rank those they
name, a sample gives in the same way the relationships for the first `h` names, or for any `h` of
the `k` ranks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s t g : ℕ} {p : I} (P : Population V k)

omit [Fintype V] [DecidableEq V] in
/-- **Section 4** (`s4:t-le-s`). An `s` stage sample contains the data of a `t` stage sample,
`t ≤ s`: its random sample and its first `t` stages. -/
theorem determinedByData_mono {α : Type*} (hts : t ≤ s) {F : Population V k → Set V → α}
    (hF : Population.DeterminedByData V k t F) : Population.DeterminedByData V k s F := by
  exact fun P P' S h => hF P P' S fun i hi => h i (P.interviewed_mono S hts hi)

/-- **Sections 3 and 4** (`s4:g-est`). Estimation of the number `M_{tkg}` of `g` person `t` step `k`
direction relationships from an `s` stage sample, for any `t`. Let `d ≥ 1` with `t ≤ s` or
`g ≤ d + s`. The number of observed relationships with `d` or more individuals in the sample is
determined by the data; divided by the probability that `d` or more of `g` individuals are in the
sample, it is an unbiased estimator of `M_{tkg}`, with the variance `M_{tkg} (1 - π) / π`. For
`t ≤ s` one can take `d = 1`, and for `t ≥ s`, `d = max 1 (g - s)`. The case `g = t + k` is the
estimation of `M_{tk}`. -/
theorem estimate_numRelationships (hp : (0 : ℝ) < p) {d : ℕ} (hd : 1 ≤ d) (hdg : d ≤ g)
    (h : t ≤ s ∨ g ≤ d + s) :
    Population.DeterminedByData V k s (fun P => P.observedAtLeast t g s d) ∧
    ∫ S, (P.observedAtLeast t g s d S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) =
      P.numRelationships t g ∧
    Var[fun S => (P.observedAtLeast t g s d S : ℝ) / tailProb g d p; setBer(Set.univ, p)] =
      P.numRelationships t g * (1 - tailProb g d p) / tailProb g d p := by
  exact ⟨fun _ _ _ h' => Finset.sum_congr rfl fun j _ => Population.observed_congr h' j,
    P.integral_estimator p hp hd hdg h, P.variance_estimator p hp hd hdg h⟩

namespace Population

omit [Fintype V] in
private lemma card_step_le (i : V) (t : ℕ) : #(P.step i t) ≤ k ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc #(P.step i (t + 1)) ≤ ∑ u ∈ P.step i t, #(P.names u) := Finset.card_biUnion_le
      _ = #(P.step i t) * k := by simp [P.card_names]
      _ ≤ k ^ (t + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right k ih

omit [Fintype V] in
/-- Those within `s` steps are at most `1 + k + ⋯ + k ^ s`. -/
private lemma card_within_le (i : V) (s : ℕ) : #(P.within s i) ≤ 1 + geomSum s k := by
  calc #(P.within s i) ≤ ∑ t ∈ Finset.range (s + 1), #(P.step i t) := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range (s + 1), k ^ t := Finset.sum_le_sum fun t _ => P.card_step_le i t
    _ = 1 + geomSum s k := by
      induction s with
      | zero => simp [geomSum]
      | succ s ih =>
        rw [Finset.sum_range_succ, ih, geomSum, geomSum, Finset.sum_Icc_succ_top (by omega),
          add_assoc]

variable {P} {A : Finset V}

omit [Fintype V] in
/-- Starting with an individual of a relationship, the first step gives, with him, `1 + k`
individuals, and each of the following steps includes at least one new individual until all are
included. -/
private lemma min_card_le_card_within (hs : 1 ≤ s) (h : P.IsRelationship s A) {i : V}
    (hi : i ∈ A) (t : ℕ) : min #A (1 + k + t) ≤ #(P.within (t + 1) i) := by
  have hsub : ∀ t, P.within t i ⊆ A := P.within_subset_of_closed
    (fun u hu => h.names_subset hs hu) hi
  induction t with
  | zero =>
    refine (min_le_right _ _).trans ?_
    have h1 : insert i (P.names i) ⊆ P.within 1 i :=
      Finset.insert_subset (P.self_mem_within 1 i)
        (P.step_one i ▸ P.step_subset_within le_rfl i)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_insert_of_notMem (P.notMem_names _), P.card_names] at h2
    simpa [add_comm] using h2
  | succ t ih =>
    by_cases hA : P.within (t + 1) i = A
    · have h1 := Finset.card_le_card (P.within_mono (t + 1).le_succ i)
      rw [hA] at h1
      exact (min_le_left _ _).trans h1
    · obtain ⟨u, hu, j, hj, hjA⟩ := h.exists_mem_names hs (hsub (t + 1))
        ⟨i, P.self_mem_within _ i⟩ hA
      have h1 : P.within (t + 1) i ⊂ P.within (t + 1 + 1) i := by
        refine (Finset.ssubset_iff_of_subset (P.within_mono (t + 1).le_succ i)).2
          ⟨j, ?_, (Finset.mem_sdiff.1 hjA).2⟩
        rw [within_succ']
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, hj⟩)
      have := Finset.card_lt_card h1
      omega

omit [Fintype V] in
/-- In a relationship of two steps and two directions with `7 = 1 + 2 + 4` individuals, the
individuals on steps `0`, `1` and `2` from `i` are distinct: `j` is `i`, or `i` names `j`, or `i`
names exactly one individual who names `j`, and only one of these holds. -/
private lemma walk_count_eq_one {P : Population V 2} (h : P.IsRelationship 2 A) (hA : #A = 7)
    {i j : V} (hi : i ∈ A) (hj : j ∈ A) :
    (if i = j then 1 else 0) + (if j ∈ P.names i then 1 else 0) +
      #{u ∈ P.names i | j ∈ P.names u} = 1 := by
  have hn : ∀ u ∈ A, P.names u ⊆ A := fun u hu => h.names_subset (by norm_num) hu
  have hle : ∀ j ∈ A, 1 ≤ (if i = j then 1 else 0) + (if j ∈ P.names i then 1 else 0) +
      #{u ∈ P.names i | j ∈ P.names u} := by
    intro j hj
    rw [← h i hi, mem_within] at hj
    obtain ⟨t, ht, hj⟩ := hj
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · rw [step_zero, Finset.mem_singleton] at hj
      simp only [hj, ite_true]
      omega
    · rw [step_one] at hj
      simp only [hj, ite_true]
      omega
    · obtain ⟨u, hu, hj⟩ := P.mem_step_succ.1 hj
      rw [step_one] at hu
      have : 0 < #{u ∈ P.names i | j ∈ P.names u} :=
        Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hj⟩⟩
      omega
  have hsum : ∑ _j ∈ A, 1 = ∑ j ∈ A, ((if i = j then 1 else 0) +
      (if j ∈ P.names i then 1 else 0) + #{u ∈ P.names i | j ∈ P.names u}) := by
    have h1 : ∑ j ∈ A, (if j ∈ P.names i then 1 else 0) = 2 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hn i hi),
        P.card_names]
    have h2 : ∑ j ∈ A, #{u ∈ P.names i | j ∈ P.names u} = 4 := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun u hu => ?_, Finset.sum_const, P.card_names,
        smul_eq_mul]
      rotate_left
      · exact 2
      · rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (hn u (hn i hi hu)), P.card_names]
      · rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
    simp [hi, hA]
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 hsum j hj).symm

end Population

/-- **Section 4** (`s4:g-eq`). `M_{skg} = M_{g-k,k}` for `1 + k ≤ g ≤ s + k`: starting with an
individual of a `g` person `s` step relationship, the steps `1, …, g - k` include all its
individuals. -/
theorem relationships_eq_of_le (hg : 1 + k ≤ g) (hgs : g ≤ s + k) :
    P.relationships s g = P.relationships (g - k) g := by
  have hs : 1 ≤ s := by omega
  ext A
  simp only [Population.mem_relationships]
  refine and_congr_right fun hA => ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have hc := P.within_subset_of_closed (fun u hu => h.names_subset hs hu) hi (g - k)
    refine Finset.eq_of_subset_of_card_le hc ?_
    have h1 := Population.min_card_le_card_within hs h hi (g - k - 1)
    rw [show g - k - 1 + 1 = g - k by omega] at h1
    omega
  · refine (P.within_subset_of_closed (fun u hu => h.names_subset (by omega) hu) hi s).antisymm ?_
    conv_lhs => rw [← h i hi]
    exact P.within_mono (by omega) i

/-- **Section 4** (`s4:g-bound`). A relationship of `s` steps has between `1 + k` and `1 + c_{sk}`
individuals. -/
theorem card_relationship_le {A : Finset V} (hA : A ∈ P.relationships s g) (hs : 1 ≤ s)
    (hne : A.Nonempty) : 1 + k ≤ g ∧ g ≤ 1 + geomSum s k := by
  refine ⟨by have := Population.lt_of_mem_relationships hA hs hne; omega, ?_⟩
  obtain ⟨hg, hrel⟩ := Population.mem_relationships.1 hA
  obtain ⟨i, hi⟩ := hne
  rw [← hg, ← hrel i hi]
  exact P.card_within_le i s

/-- **Section 4** (`s4:g-bound-not-attained`). The upper bound `1 + c_{sk}` is not attainable for
some values of `s` and `k`: no population has a relationship of two steps and two directions with
`1 + 2 + 4 = 7` individuals. -/
theorem not_exists_relationship_two_two (N : ℕ) (P : Population (Fin N) 2) :
    P.numRelationships 2 (1 + geomSum 2 2) = 0 := by
  rw [Population.numRelationships, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hc, h⟩ := Population.mem_relationships.1 hA
  have h7 : #A = 7 := by rw [hc]; decide
  have hn : ∀ i ∈ A, P.names i ⊆ A := fun i hi => h.names_subset (by norm_num) hi
  -- `X` is the matrix of the namings in `A`, modulo `3`, and `J` has all its entries equal to one.
  let X : Matrix A A (ZMod 3) := .of fun i j => if j.1 ∈ P.names i then 1 else 0
  let J : Matrix A A (ZMod 3) := .of fun _ _ => 1
  have hcount : ∀ (i : A) (q : Fin N → Prop) [DecidablePred q],
      ∑ u : A, (if u.1 ∈ P.names i then 1 else 0) * (if q u then 1 else 0) =
        ((#{u ∈ P.names i | q u} : ℕ) : ZMod 3) := by
    intro i q _
    rw [Finset.sum_coe_sort A fun u => (if u ∈ P.names i then 1 else 0) * (if q u then 1 else 0)]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hn i i.2), Finset.sum_boole]
  -- Each individual reaches each other one by exactly one walk of at most two steps.
  have h1 : 1 + X + X * X = J := by
    ext i j
    have := congrArg (Nat.cast : ℕ → ZMod 3) (Population.walk_count_eq_one h h7 i.2 j.2)
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [X, J, Matrix.of_apply]
    rw [hcount i fun u => j.1 ∈ P.names u]
    push_cast at this
    rwa [if_congr (show i = j ↔ (i : Fin N) = j from Subtype.ext_iff) rfl rfl]
  have h2 : X * J = 2 • J := by
    ext i j
    have := hcount i fun _ => True
    simp only [ite_true, mul_one, Finset.filter_true, P.card_names] at this
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [X, J, Matrix.of_apply, mul_one]
    exact this.trans (by simp)
  -- Hence two closed walks of three steps start at each individual.
  have h3 : X ^ 3 = J + 1 := by
    have e1 : X * X = J - 1 - X := by rw [← h1]; abel
    calc X ^ 3 = X * (X * X) := by rw [pow_succ', pow_two]
      _ = X * J - X - X * X := by rw [e1, mul_sub, mul_sub, mul_one, e1]
      _ = J + 1 := by rw [h2, e1, two_smul]; abel
  -- The number of closed walks of three steps is a multiple of `3`, since nobody names himself.
  have h4 := ZMod.trace_pow_card X
  have h5 : X.trace = 0 := by simp [Matrix.trace, X, P.notMem_names]
  rw [h3, h5, Matrix.trace_add, Matrix.trace_one, Fintype.card_coe, h7] at h4
  have h6 : J.trace = 7 := by simp [Matrix.trace, J, h7]
  rw [h6] at h4
  exact absurd h4 (by decide)

/-- **Section 4** (`s4:g-one`). From the bounds on `g`: for `s = 1` every relationship has `g = 1 + k`
individuals, and for `k = 1` it has at most `1 + s`. Thus `M_{skg} = M_{g-k,k}` for all `g` between
`1 + k` and `1 + c_{sk}` when `s = 1` or `k = 1`. -/
theorem relationships_eq_of_one (hs : 1 ≤ s) (h : s = 1 ∨ k = 1) (hg : 1 + k ≤ g)
    (hgc : g ≤ 1 + geomSum s k) :
    (∀ A ∈ P.relationships s g, A.Nonempty → (s = 1 → g = 1 + k) ∧ (k = 1 → g ≤ 1 + s)) ∧
      P.relationships s g = P.relationships (g - k) g := by
  have h1 : geomSum 1 k = k := by simp [geomSum]
  have h2 : geomSum s 1 = s := by simp [geomSum]
  refine ⟨fun A hA hne => ?_, relationships_eq_of_le P hg ?_⟩
  · have h3 := card_relationship_le P hA hs hne
    exact ⟨by rintro rfl; omega, by rintro rfl; omega⟩
  rcases h with rfl | rfl <;> omega

/-- A population in which each individual, if asked, would list `k` different individuals other than
himself in a specified order. -/
structure RankedPopulation (V : Type*) (k : ℕ) where
  /-- The individual whom an individual lists at each rank. -/
  list : V → Fin k ↪ V
  /-- Nobody lists himself. -/
  list_ne : ∀ i r, list i r ≠ i

namespace RankedPopulation

variable (R : RankedPopulation V k)

omit [Fintype V] in
/-- The population obtained when considering a specified set `H` of `h` of the `k` ranks. -/
def restrict {h : ℕ} (H : Finset (Fin k)) (hH : #H = h) : Population V h where
  names i := H.map (R.list i)
  notMem_names i := by simp [R.list_ne]
  card_names i := by simp [hH]

/-- The population obtained when considering all the individuals listed. -/
def all : Population V k := R.restrict Finset.univ (by simp)

omit [Fintype V] [DecidableEq V] in
/-- The individuals interviewed when asking for the ranks of `H` only are interviewed when asking
for all of them. -/
private lemma interviewed_restrict_subset {h : ℕ} (H : Finset (Fin k)) (hH : #H = h) (S : Set V)
    (t : ℕ) : (R.restrict H hH).interviewed S t ⊆ R.all.interviewed S t := by
  induction t with
  | zero => exact subset_rfl
  | succ t ih =>
    rw [Population.interviewed_succ', Population.interviewed_succ']
    refine Set.union_subset_union ih ?_
    rintro j ⟨i, hi, hj⟩
    exact ⟨i, ih hi, Finset.map_subset_map.2 (Finset.subset_univ H) hj⟩

/-- **Section 4** (`s4:ranked`). When the individuals list `k` others in a specified order, the
number `M_{th}` of `t + h` person `t` step `h` direction relationships obtained when considering any
specified set `H` of `h` ranks (the first `h` individuals listed, for instance), `t ≤ s`, can be
estimated from an `s` stage `k` name snowball sample: the estimator is determined by the lists of
the individuals interviewed, and it is unbiased. More generally, this holds for the relationships of
`g` persons, and with `d` as in `estimate_numRelationships`. -/
theorem estimate_restrict (hp : (0 : ℝ) < p) {h : ℕ} {H : Finset (Fin k)} (hH : #H = h) {d : ℕ}
    (hd : 1 ≤ d) (hdg : d ≤ g) (hts : t ≤ s ∨ g ≤ d + s) :
    (∀ (R' : RankedPopulation V k) (S : Set V),
      (∀ i ∈ R.all.interviewed S s, R.list i = R'.list i) →
        (R.restrict H hH).observedAtLeast t g s d S =
          (R'.restrict H hH).observedAtLeast t g s d S) ∧
    ∫ S, ((R.restrict H hH).observedAtLeast t g s d S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) =
      (R.restrict H hH).numRelationships t g ∧
    Var[fun S => ((R.restrict H hH).observedAtLeast t g s d S : ℝ) / tailProb g d p;
        setBer(Set.univ, p)] =
      (R.restrict H hH).numRelationships t g * (1 - tailProb g d p) / tailProb g d p := by
  obtain ⟨h1, h2, h3⟩ := estimate_numRelationships (s := s) (R.restrict H hH) hp hd hdg hts
  refine ⟨fun R' S hR => h1 _ _ S fun i hi => ?_, h2, h3⟩
  simp only [restrict]
  rw [hR i (R.interviewed_restrict_subset H hH S s hi)]

end RankedPopulation

end Goodman1961
