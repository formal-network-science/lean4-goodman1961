module

public import Goodman1961.General.Comparison
public import Goodman1961.General.OtherSizes

/-!
# Section 3: circular relationships

The case `k = 1`: each individual would name one other individual. The `s + 1` person `s` step one
direction relationships are the circular relationships, and they are the closed irreducible systems
of `s + 1` individuals. The results of Section 2 extend to them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : ℕ} {p p' : I} (P : Population V 1)

/-- The `s + 1` individuals of `A` form a circular relationship: they can be arranged so that the
first would name the second, the second would name the third, …, and the last would name the first.
-/
def IsCircular (P : Population V 1) (s : ℕ) (A : Finset V) : Prop :=
  ∃ e : ZMod (s + 1) ↪ V, (∀ i : V, i ∈ A ↔ ∃ a, e a = i) ∧ ∀ a, e (a + 1) ∈ P.names (e a)

/-- The individuals of `A` form a closed system: each of them names an individual of `A`. -/
def IsClosedSystem (P : Population V 1) (A : Finset V) : Prop := ∀ i ∈ A, ∃ j ∈ A, j ∈ P.names i

/-- A system is irreducible when no proper subset of its individuals forms a closed system. -/
def IsIrreducibleSystem (P : Population V 1) (A : Finset V) : Prop :=
  ∀ B ⊂ A, B.Nonempty → ¬ IsClosedSystem P B

/-- The individual whom `i` would name. -/
noncomputable def next (P : Population V 1) (i : V) : V :=
  (Finset.card_eq_one.1 (P.card_names i)).choose

omit [Fintype V] [DecidableEq V] in
lemma names_eq (i : V) : P.names i = {next P i} :=
  (Finset.card_eq_one.1 (P.card_names i)).choose_spec

omit [Fintype V] [DecidableEq V] in
lemma mem_names_iff {i j : V} : j ∈ P.names i ↔ j = next P i := by
  rw [names_eq, Finset.mem_singleton]

omit [Fintype V] in
lemma step_eq (i : V) (t : ℕ) : P.step i t = {(next P)^[t] i} := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Population.step, ih, Finset.singleton_biUnion, names_eq, Function.iterate_succ_apply']

omit [Fintype V] in
lemma within_eq (i : V) (s : ℕ) :
    P.within s i = (Finset.range (s + 1)).image fun t => (next P)^[t] i := by
  ext j
  simp only [Population.mem_within, step_eq, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma isClosedSystem_iff {A : Finset V} : IsClosedSystem P A ↔ ∀ i ∈ A, next P i ∈ A := by
  simp only [IsClosedSystem, mem_names_iff]
  exact ⟨fun h i hi => by obtain ⟨j, hj, rfl⟩ := h i hi; exact hj, fun h i hi => ⟨_, h i hi, rfl⟩⟩

omit [Fintype V] in
/-- In a closed irreducible system, each step from an individual includes a new one until all are
included. -/
private lemma min_card_le {A : Finset V} (hA : IsClosedSystem P A) (hI : IsIrreducibleSystem P A)
    {i : V} (hi : i ∈ A) (t : ℕ) : P.within t i ⊆ A ∧ min #A (t + 1) ≤ #(P.within t i) := by
  have hsub (t : ℕ) : P.within t i ⊆ A := P.within_subset_of_closed (fun j hj => by
    rw [names_eq, Finset.singleton_subset_iff]; exact (isClosedSystem_iff P).1 hA j hj) hi t
  refine ⟨hsub t, ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne (P.within t i) A with h | h
    · exact (min_le_left _ _).trans (Finset.card_le_card (h ▸ P.within_mono (Nat.le_succ t) i))
    · have := hI _ ((hsub t).ssubset_of_ne h) ⟨i, P.self_mem_within t i⟩
      rw [isClosedSystem_iff] at this
      push Not at this
      obtain ⟨j, hj, hj'⟩ := this
      have hlt : #(P.within t i) < #(P.within (t + 1) i) := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (P.within_mono (Nat.le_succ t) i)).2 ⟨next P j, by
          rw [P.within_succ']
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, (mem_names_iff P).2 rfl⟩),
            hj'⟩)
      omega

omit [Fintype V] in
/-- In a closed irreducible system of `s + 1` individuals, all are within `s` steps of each. -/
private lemma within_eq_of_closed {A : Finset V} (hc : #A = s + 1) (hA : IsClosedSystem P A)
    (hI : IsIrreducibleSystem P A) {i : V} (hi : i ∈ A) : P.within s i = A := by
  obtain ⟨h1, h2⟩ := min_card_le P hA hI hi s
  exact Finset.eq_of_subset_of_card_le h1 (by omega)

omit [Fintype V] in
/-- **Section 3** (`s3:closed`). The `s + 1` person circular relationships are the closed
irreducible systems of `s + 1` individuals. -/
theorem isCircular_iff_closed (A : Finset V) :
    IsCircular P s A ↔ #A = s + 1 ∧ IsClosedSystem P A ∧ IsIrreducibleSystem P A := by
  constructor
  · rintro ⟨e, he, hn⟩
    have hA : A = Finset.univ.map e := by ext i; simp [he]
    have hnext (a : ZMod (s + 1)) : next P (e a) = e (a + 1) := ((mem_names_iff P).1 (hn a)).symm
    refine ⟨by rw [hA, Finset.card_map, Finset.card_univ, ZMod.card], ?_, ?_⟩
    · rw [isClosedSystem_iff]
      intro i hi
      obtain ⟨a, rfl⟩ := (he i).1 hi
      exact (he _).2 ⟨a + 1, (hnext a).symm⟩
    · intro B hB ⟨i, hi⟩ hcl
      rw [isClosedSystem_iff] at hcl
      obtain ⟨a, rfl⟩ := (he i).1 (hB.1 hi)
      have hall (n : ℕ) : e (a + n) ∈ B := by
        induction n with
        | zero => simpa using hi
        | succ n ih => rw [Nat.cast_succ, ← add_assoc, ← hnext]; exact hcl _ ih
      refine hB.2 fun j hj => ?_
      obtain ⟨b, rfl⟩ := (he j).1 hj
      have := hall (b - a).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  · rintro ⟨hc, hA, hI⟩
    obtain ⟨i, hi⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have hw := within_eq_of_closed P hc hA hI hi
    rw [within_eq] at hw
    have hinj : Set.InjOn (fun t => (next P)^[t] i) (Finset.range (s + 1)) :=
      Finset.card_image_iff.1 (by rw [hw, hc, Finset.card_range])
    have hcl := (isClosedSystem_iff P).1 hA
    have himg : A.image (next P) = A := by
      by_contra h
      have hsub : A.image (next P) ⊆ A := Finset.image_subset_iff.2 hcl
      refine hI _ (hsub.ssubset_of_ne h) ⟨_, Finset.mem_image_of_mem _ hi⟩ ?_
      rw [isClosedSystem_iff]
      exact fun j hj => Finset.mem_image_of_mem _ (hsub hj)
    have hnextinj : Set.InjOn (next P) A := Finset.card_image_iff.1 (by rw [himg])
    have hmem (t : ℕ) (ht : t < s + 1) : (next P)^[t] i ∈ A := by
      rw [← hw]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 ht)
    have hlast : (next P)^[s + 1] i = i := by
      have h1 : (next P)^[s + 1] i ∈ A := by
        rw [Function.iterate_succ_apply']; exact hcl _ (hmem s (by omega))
      rw [← hw] at h1
      obtain ⟨m, hm, hm'⟩ := Finset.mem_image.1 h1
      rw [Finset.mem_range] at hm
      rcases m with _ | m
      · exact hm'.symm
      · exfalso
        simp only [Function.iterate_succ_apply'] at hm'
        have := hinj (by simpa using by omega) (by simp)
          (hnextinj (hmem m (by omega)) (hmem s (by omega)) hm')
        omega
    have he : Function.Injective fun a : ZMod (s + 1) => (next P)^[a.val] i := fun a b hab =>
      (ZMod.val_injective (s + 1)).eq_iff.1 (hinj (Finset.mem_coe.2 (Finset.mem_range.2 a.val_lt))
        (Finset.mem_coe.2 (Finset.mem_range.2 b.val_lt)) hab)
    refine ⟨⟨_, he⟩, fun j => ?_, fun a => ?_⟩
    · rw [← hw, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(t : ZMod (s + 1)), ?_⟩
        change (next P)^[(t : ZMod (s + 1)).val] i = _
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 ht)]
      · rintro ⟨a, rfl⟩
        exact ⟨a.val, Finset.mem_range.2 (ZMod.val_lt a), rfl⟩
    · rw [mem_names_iff]
      change (next P)^[(a + 1).val] i = next P ((next P)^[a.val] i)
      rw [← Function.iterate_succ_apply' (next P)]
      have ha := a.val_lt
      have h1 : (a + 1).val = (a.val + 1) % (s + 1) := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
      rcases Nat.lt_or_ge (a.val + 1) (s + 1) with hlt | hge
      · rw [h1, Nat.mod_eq_of_lt hlt]
      · have h2 : a.val + 1 = s + 1 := by omega
        rw [h1, Nat.succ_eq_add_one, h2, Nat.mod_self, hlast]
        rfl

/-- **Section 3** (`s3:direction`). The `s + 1` person circular relationships are the `s + 1` person
`s` step one direction relationships. -/
theorem isCircular_iff_mem_relationships (hs : 1 ≤ s) (A : Finset V) :
    IsCircular P s A ↔ A ∈ P.relationships s (s + 1) := by
  rw [isCircular_iff_closed, Population.mem_relationships]
  refine ⟨fun ⟨hc, hA, hI⟩ => ⟨hc, fun i hi => within_eq_of_closed P hc hA hI hi⟩, fun ⟨hc, h⟩ =>
    ⟨hc, ?_, ?_⟩⟩
  · rw [isClosedSystem_iff]
    intro i hi
    exact h.names_subset hs hi ((mem_names_iff P).2 rfl)
  · intro B hB hne hcl
    obtain ⟨i, hi, j, hj, hj'⟩ := h.exists_mem_names hs hB.1 hne hB.ne
    rw [(mem_names_iff P).1 hj] at hj'
    exact (Finset.mem_sdiff.1 hj').2 ((isClosedSystem_iff P).1 hcl i hi)

/-- **Section 3** (`s3:x`). The number `x_{s1} = w_{s,1,1} + ⋯ + w_{s,1,s+1}` of circular
relationships observed in an `s` stage one name sample has a binomial distribution with expected
value `M_{s1} (1 - (1 - p) ^ (s + 1))`. -/
theorem circular_hasLaw_x (s : ℕ) :
    ∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ (s + 1) ∧
      HasLaw (P.observedAtLeast s (s + 1) s 1) Bin(P.numRelationships s (s + 1), r)
        setBer(Set.univ, p) ∧
      ∫ S, (P.observedAtLeast s (s + 1) s 1 S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships s (s + 1) * (1 - (1 - (p : ℝ)) ^ (s + 1)) := by
  exact hasLaw_x P s

/-- **Section 3** (`s3:Mhat`). The estimator `M̂_{s1} = x_{s1} / (1 - (1 - p) ^ (s + 1))` is
unbiased, with variance `M_{s1} (1 - p) ^ (s + 1) / (1 - (1 - p) ^ (s + 1))`, and the estimator
`M̂_{s1} (1 - p) ^ (s + 1) / (1 - (1 - p) ^ (s + 1))` of this variance is unbiased, whether or not
the population size is known. -/
theorem circular_Mhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + 1) s 1 S : ℝ) /
      (1 - (1 - (p : ℝ)) ^ (s + 1)) ∂setBer(Set.univ, p) =
      P.numRelationships s (s + 1) ∧
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + 1) * (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)) ∧
    ∫ S, (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)) *
        (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)) ∂setBer(Set.univ, p) =
      P.numRelationships s (s + 1) * (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)) := by
  exact ⟨integral_Mhat P hp hs, variance_Mhat P hp hs,
    (integral_varhat P hp hs).trans (variance_Mhat P hp hs)⟩

/-- **Section 3** (`s3:mvu`), corrected. If the population characteristics, its size included, are
unknown, `M̂_{s1}` has minimum variance among all unbiased estimators of `M_{s1}` based on the
simplified set of data, at every population except those with one relationship and one other
individual, or two when `s = 1` (`variance_Mhat_le`, `exists_variance_lt_Mhat`). -/
theorem circular_variance_Mhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s)
    {f : (Finset.Icc 1 (s + 1) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.simplified s (s + 1) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + 1))
    (hP : ¬ (P.numRelationships s (s + 1) = 1 ∧
      (P.numOutside s (s + 1) = 1 ∨ s = 1 ∧ P.numOutside s (s + 1) = 2))) :
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + 1) s 1 S); setBer(Set.univ, p)] := by
  refine variance_Mhat_le P hp hs le_rfl hf fun ⟨h1, h2⟩ => hP ⟨h1, ?_⟩
  rcases h2 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- **Section 3** (`s3:var-mvu`), corrected. The estimator of the variance of `M̂_{s1}` has minimum
variance among all unbiased estimators of this variance based on the simplified set of data, with
the exceptions of `circular_variance_Mhat_le`. -/
theorem circular_variance_varhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s)
    {f : (Finset.Icc 1 (s + 1) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.simplified s (s + 1) s 1 S) ∂setBer(Set.univ, p) =
        Q.numRelationships s (s + 1) * (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)))
    (hP : ¬ (P.numRelationships s (s + 1) = 1 ∧
      (P.numOutside s (s + 1) = 1 ∨ s = 1 ∧ P.numOutside s (s + 1) = 2))) :
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)) *
        (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)); setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + 1) s 1 S); setBer(Set.univ, p)] := by
  refine variance_varhat_le P hp hs le_rfl (fun N Q => (hf N Q).trans (variance_Mhat Q hp hs).symm)
    fun ⟨h1, h2⟩ => hP ⟨h1, ?_⟩
  rcases h2 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- **Section 3** (`s3:N-known`). When the population size `N` is known,
`(s + 1) M_{s1} + T_{s1} = N`, the variable `z_{s1}` is binomial, `z_{s1} / p` is an unbiased
estimator of `T_{s1}`, and `M̃_{s1} = (N - z_{s1} / p) / (s + 1)` is an unbiased estimator of
`M_{s1}`, with variance `T_{s1} (1 - p) / (p (s + 1) ^ 2)` and independent of `M̂_{s1}`. -/
theorem circular_known_size (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    (s + 1) * P.numRelationships s (s + 1) + P.numOutside s (s + 1) = Fintype.card V ∧
    HasLaw (P.sampledOutside s (s + 1)) Bin(P.numOutside s (s + 1), p) setBer(Set.univ, p) ∧
    ∫ S, (P.sampledOutside s (s + 1) S : ℝ) / p ∂setBer(Set.univ, p) = P.numOutside s (s + 1) ∧
    ∫ S, ((Fintype.card V : ℝ) - P.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ)
        ∂setBer(Set.univ, p) = P.numRelationships s (s + 1) ∧
    Var[fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ);
        setBer(Set.univ, p)] =
      P.numOutside s (s + 1) * (1 - p) / (p * (s + 1 : ℕ) ^ 2) ∧
    IndepFun (fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)))
      (fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ))
      setBer(Set.univ, p) := by
  exact known_size P hp hs

/-- The population in which each individual names the next one, and the last names the first. -/
def circle (n : ℕ) (hn : 1 ≤ n) : Population (Fin (n + 1)) 1 where
  names i := {i + 1}
  notMem_names i := by
    have : NeZero n := ⟨by omega⟩
    simp
  card_names i := by simp

lemma isCircular_circle (n : ℕ) (hn : 1 ≤ n) : IsCircular (circle n hn) n Finset.univ :=
  ⟨⟨fun a : Fin (n + 1) => a, fun _ _ h => h⟩, fun i => by simpa using ⟨i, rfl⟩, fun a =>
    Finset.mem_singleton_self _⟩

/-- **Section 3** (`s3:N-known-mvu`). When the population size is known, `M̂_{s1}` need not have
minimum variance: for the populations of `s + 1` individuals, `M̃_{s1}` has a smaller variance at
the population that is one circular relationship. The same is true of the estimator of the variance
of `M̂_{s1}`: see `known_size_not_minimum`, for all `s` and `k`. -/
theorem circular_known_size_not_minimum (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) :
    ∃ Q : Population (Fin (s + 1)) 1,
      Var[fun S => (((s + 1 : ℕ) : ℝ) - Q.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ);
          setBer(Set.univ, p)] <
        Var[fun S => (Q.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
          setBer(Set.univ, p)] := by
  have hmem := (isCircular_iff_mem_relationships (circle s hs) hs _).1 (isCircular_circle s hs)
  have hM : (circle s hs).numRelationships s (s + 1) = 1 := by
    have h1 := (circle s hs).mul_numRelationships_add_numOutside s (s + 1)
    have h2 : 0 < (circle s hs).numRelationships s (s + 1) := Finset.card_pos.2 ⟨_, hmem⟩
    rw [Fintype.card_fin] at h1
    nlinarith
  have hT : (circle s hs).numOutside s (s + 1) = 0 := by
    have h1 := (circle s hs).mul_numRelationships_add_numOutside s (s + 1)
    rw [Fintype.card_fin, hM] at h1
    omega
  refine ⟨circle s hs, ?_⟩
  have h := (known_size (circle s hs) hp0 hs).2.2.2.2.1
  rw [Fintype.card_fin] at h
  rw [h, variance_Mhat _ hp0 hs, hM, hT]
  have hq : (0 : ℝ) < 1 - p := by linarith
  have h1 : (1 - (p : ℝ)) ^ (s + 1) < 1 := pow_lt_one₀ hq.le (by linarith) (by omega)
  have h2 : (0 : ℝ) < 1 - (1 - (p : ℝ)) ^ (s + 1) := by linarith
  simp only [Nat.cast_zero, zero_mul, zero_div, Nat.cast_one, one_mul]
  positivity

lemma geomSum_one_right (s : ℕ) : geomSum s 1 = s := by simp [geomSum]

/-- **Section 3** (`s3:interview`). The expected number of individuals interviewed in an `s` stage
one name sample is
`N ∑_i [1 - (1 - p) ^ (i + 1)] b_{s1}(i) = N {1 - ∑_i (1 - p) ^ (i + 1) b_{s1}(i)}`; the proportions
`b_{s1}(i)` sum to one and the mean influence score is at most `s`. -/
theorem circular_integral_interviewed [Nonempty V] (s : ℕ) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ (i + 1)) * P.influenceProportion s i ∧
      ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ (i + 1) * P.influenceProportion s i) ∧
      ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion s i = 1 ∧
      ∑ i ∈ Finset.range (Fintype.card V), i * P.influenceProportion s i ≤ s := by
  have h := integral_interviewed (p := p) P s
  refine ⟨h.1, h.2, sum_influenceProportion P s, ?_⟩
  simpa [geomSum_one_right] using sum_mul_influenceProportion_le P s

/-- In a circular relationship of the whole population, of more than `s` individuals, each
individual is named by `s` others in `s` steps or less. -/
private lemma influence_eq_of_isCircular {n : ℕ} (hs : s ≤ n) (h : IsCircular P n Finset.univ)
    (i : V) :
    P.influence s i = s := by
  obtain ⟨e, he, hn⟩ := h
  have hnext (a : ZMod (n + 1)) : next P (e a) = e (a + 1) := ((mem_names_iff P).1 (hn a)).symm
  have hiter (t : ℕ) (a : ZMod (n + 1)) : (next P)^[t] (e a) = e (a + t) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, hnext, Nat.cast_succ, add_assoc]
  obtain ⟨b, rfl⟩ := (he i).1 (Finset.mem_univ i)
  have hcast {t u : ℕ} (ht : t ≤ s) (hu : u ≤ s) (h : (t : ZMod (n + 1)) = u) : t = u := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hset : ({j | j ≠ e b ∧ e b ∈ P.within s j} : Finset V) =
      (Finset.Icc 1 s).image fun t : ℕ => e (b - t) := by
    ext j
    obtain ⟨a, rfl⟩ := (he j).1 (Finset.mem_univ j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, within_eq, Finset.mem_image,
      Finset.mem_range, Finset.mem_Icc, hiter, e.injective.eq_iff, ne_eq]
    constructor
    · rintro ⟨hne, t, ht, rfl⟩
      refine ⟨t, ⟨Nat.one_le_iff_ne_zero.2 ?_, by omega⟩, by simp⟩
      rintro rfl
      simp at hne
    · rintro ⟨t, ⟨ht1, ht⟩, rfl⟩
      refine ⟨fun h => ?_, t, by omega, by simp⟩
      have : ((t : ℕ) : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by simpa using h
      have := hcast ht (Nat.zero_le s) this
      omega
  rw [Population.influence, hset, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro t ht u hu h
  simp only [Finset.coe_Icc, Set.mem_Icc] at ht hu
  exact hcast ht.2 hu.2 (by simpa using h)

/-- **Section 3** (`s3:max`). For all `N > s`, the maximum expected number of individuals
interviewed is `N (1 - (1 - p) ^ (s + 1))`. It is attained when `b_{s1}(s) = 1`, for example if the
individuals of the population form an `N` person circular relationship. -/
theorem circular_isGreatest (hs : 1 ≤ s) {N : ℕ} (hN : s < N) (p : I) :
    IsGreatest {e : ℝ | ∃ Q : Population (Fin N) 1,
        e = ∫ S, ((Q.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p)}
      (N * (1 - (1 - (p : ℝ)) ^ (s + 1))) ∧
    (∀ Q : Population (Fin N) 1, Q.influenceProportion s s = 1 →
      ∫ S, ((Q.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        N * (1 - (1 - (p : ℝ)) ^ (s + 1))) ∧
    (∀ Q : Population (Fin N) 1, IsCircular Q (N - 1) Finset.univ → Q.influenceProportion s s = 1) ∧
    ∃ Q : Population (Fin N) 1, IsCircular Q (N - 1) Finset.univ := by
  have hcirc (Q : Population (Fin N) 1) (hQ : IsCircular Q (N - 1) Finset.univ) :
      Q.influenceProportion s s = 1 := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [Population.influenceProportion, Finset.filter_true_of_mem fun i _ =>
      influence_eq_of_isCircular Q (by omega) hQ i, Finset.card_univ, Fintype.card_fin,
        div_self this]
  have hval (Q : Population (Fin N) 1) (hQ : Q.influenceProportion s s = 1) :
      ∫ S, ((Q.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        N * (1 - (1 - (p : ℝ)) ^ (s + 1)) := by
    have : NeZero N := ⟨by omega⟩
    have hs' : s ∈ Finset.range (Fintype.card (Fin N)) := by simpa using hN
    rw [(circular_integral_interviewed Q s).1, Finset.sum_eq_single_of_mem s hs' fun i hi his => by
      rw [influenceProportion_eq_zero_of_eq_one Q hQ hs' hi his, mul_zero], hQ, mul_one,
        Fintype.card_fin]
  have hex : ∃ Q : Population (Fin N) 1, IsCircular Q (N - 1) Finset.univ := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact ⟨circle n (by omega), isCircular_circle n (by omega)⟩
  refine ⟨⟨?_, ?_⟩, hval, hcirc, hex⟩
  · obtain ⟨Q, hQ⟩ := hex
    exact ⟨Q, (hval Q (hcirc Q hQ)).symm⟩
  · rintro _ ⟨Q, rfl⟩
    have : NeZero N := ⟨by omega⟩
    obtain ⟨-, h1, h2, h3⟩ := circular_integral_interviewed (p := p) Q s
    have h4 := pow_le_sum_pow_mul (fun i _ => influenceProportion_nonneg Q s i) h2 h3 p
    rw [h1, Fintype.card_fin] at *
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (Nat.cast_nonneg N)
    simp_rw [pow_succ', mul_assoc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 p.2.2)

/-- **Section 3** (`s3:invert`). The value of `p` for which the maximum expected proportion of the
population interviewed is `f`: `p = 1 - (1 - f) ^ (1 / (s + 1))`. -/
theorem circular_eq_one_sub_rpow {p f : ℝ} (hp : p ≤ 1) (s : ℕ) (hf : f = 1 - (1 - p) ^ (s + 1)) :
    p = 1 - (1 - f) ^ (1 / ((s : ℝ) + 1)) := by
  have := eq_one_sub_rpow (f := f) hp s 1 (by rw [geomSum_one_right]; exact hf)
  rwa [geomSum_one_right] at this

/-- **Section 3** (`s3:P`). For `k = 1`, `P_{s-1,1} = (1 - p') ^ (s + 1) + (s + 1) (1 - p') ^ s p'`.
-/
theorem missProb_one (s : ℕ) (p' : I) :
    missProb s 1 p' = (1 - (p' : ℝ)) ^ (s + 1) + (s + 1) * (1 - (p' : ℝ)) ^ s * p' := by
  rw [missProb, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- **Section 3** (`s3:Mstar`). From an `s - 1` stage one name sample with sampling fraction `p'`,
the number `w_{s1} = w_{s,1,2} + ⋯ + w_{s,1,s+1}` is binomial with expected value
`M_{s1} (1 - P_{s-1,1})`, and `M*_{s1} = w_{s1} / (1 - P_{s-1,1})` is an unbiased estimator of
`M_{s1}` with variance `M_{s1} P_{s-1,1} / (1 - P_{s-1,1})`. -/
theorem circular_Mstar (hp : (0 : ℝ) < p') (hs : 1 ≤ s) :
    (∃ r : I, (r : ℝ) = 1 - missProb s 1 p' ∧
      HasLaw (P.observedAtLeast s (s + 1) (s - 1) 2) Bin(P.numRelationships s (s + 1), r)
        setBer(Set.univ, p')) ∧
    ∫ S, (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) ∂setBer(Set.univ, p') =
      P.numRelationships s (s + 1) * (1 - missProb s 1 p') ∧
    ∫ S, (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) /
      (1 - missProb s 1 p') ∂setBer(Set.univ, p') =
      P.numRelationships s (s + 1) ∧
    Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
        setBer(Set.univ, p')] =
      P.numRelationships s (s + 1) * missProb s 1 p' / (1 - missProb s 1 p') := by
  obtain ⟨r, hr, hlaw, hE⟩ := hasLaw_w (p' := p') P hs
  exact ⟨⟨r, hr, hlaw⟩, hE, integral_variance_Mstar P hp hs⟩

/-- **Section 3** (`s3:Mstar-mvu`). `M*_{s1}` has minimum variance among the unbiased estimators of
`M_{s1}` based on `(w_{s,1,2}, …, w_{s,1,s+1})`, when the population characteristics are unknown. -/
theorem circular_variance_Mstar_le (hp : (0 : ℝ) < p') (hs : 1 ≤ s)
    {f : (Finset.Icc 2 (s + 1) → ℕ) → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (fun j => Q.observed s (s + 1) (s - 1) S j) ∂setBer(Set.univ, p') =
        Q.numRelationships s (s + 1)) :
    Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
        setBer(Set.univ, p')] ≤
      Var[fun S => f (fun j => P.observed s (s + 1) (s - 1) S j); setBer(Set.univ, p')] := by
  exact variance_Mstar_le P hp hs le_rfl hf

/-- **Section 3** (`s3:compare`). Comparison of an `s` stage sample and an `s - 1` stage sample with
the same maximum expected proportion of the population interviewed,
`(1 - p') ^ s = (1 - p) ^ (s + 1)`: the relative difference of the variances of `M*` and `M̂` is
`s p' / (1 - P_{s-1,1})`, and their ratio is `(1 - P_{s-1,1}) / (1 + s p' - P_{s-1,1})`. The `s`
stage sample is preferable when `p' < 1`. The hypothesis says that `p' = 1 - (1 - f) ^ (1 / s)`,
where `f = 1 - (1 - p) ^ (s + 1)` is this proportion (`fraction_iff`). -/
theorem circular_compare (hp0 : (0 : ℝ) < p) (hp1 : (p' : ℝ) < 1) (hs : 1 ≤ s)
    (h : (1 - (p' : ℝ)) ^ s = (1 - (p : ℝ)) ^ (s + 1)) (hM : 1 ≤ P.numRelationships s (s + 1)) :
    (Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
            setBer(Set.univ, p')] -
          Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
            setBer(Set.univ, p)]) /
        Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
          setBer(Set.univ, p)] =
      s * p' / (1 - missProb s 1 p') ∧
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
          setBer(Set.univ, p)] /
        Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
          setBer(Set.univ, p')] =
      (1 - missProb s 1 p') / (1 + s * p' - missProb s 1 p') ∧
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
        setBer(Set.univ, p)] <
      Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
        setBer(Set.univ, p')] := by
  set q : ℝ := 1 - (p' : ℝ) with hq
  have hq0 : 0 < q := by linarith
  have hp1' : (1 - (p : ℝ)) ^ (s + 1) < 1 :=
    pow_lt_one₀ (by linarith [p.2.2]) (by linarith) (by omega)
  have hp'0 : (0 : ℝ) < p' := by
    by_contra hcon
    have h0 : (p' : ℝ) = 0 := le_antisymm (not_lt.1 hcon) p'.2.1
    rw [← h, hq, h0] at hp1'
    simp at hp1'
  set Q : ℝ := q ^ s with hQ
  have hQ0 : 0 < Q := pow_pos hq0 s
  have hP : missProb s 1 p' = Q * (1 + s * p') := by
    rw [missProb_one, ← hq, pow_succ, hQ]
    have : q = 1 - p' := hq
    linear_combination q ^ s * this
  have hP1 : 0 < 1 - missProb s 1 p' := by
    rw [← tailProb_eq_one_sub_missProb hs]
    exact tailProb_pos hp'0 (by omega)
  have hM0 : (0 : ℝ) < P.numRelationships s (s + 1) := by exact_mod_cast hM
  rw [(circular_Mhat P hp0 hs).2.1, (circular_Mstar P hp'0 hs).2.2.2, ← h]
  set M : ℝ := (P.numRelationships s (s + 1) : ℝ)
  set R := missProb s 1 p'
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hQ1 : 0 < 1 - Q := by rw [h]; linarith
  have hsp : 0 < s * (p' : ℝ) := by positivity
  have hR0 : 0 < R := by rw [hP]; positivity
  have hden : 1 + s * (p' : ℝ) - R = (1 + s * p') * (1 - Q) := by rw [hP]; ring
  have hsub : M * R / (1 - R) - M * Q / (1 - Q) = M * Q * (s * p') / ((1 - R) * (1 - Q)) := by
    rw [div_sub_div _ _ hP1.ne' hQ1.ne']
    congr 1
    rw [hP]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub]; field_simp
  · rw [hden, div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(M * (1 - R) * (1 - Q)) * hP
  · rw [← sub_pos, hsub]; positivity

/-- **Section 3** (`s3:other-t`). From an `s` stage one name sample one can also estimate the number
`M_{t1}` of `t + 1` person circular relationships: for `t ≤ s`, with those that have an individual
in the initial sample, and for `t > s`, with those that have `t + 1 - s` or more. -/
theorem circular_other_sizes (hp : (0 : ℝ) < p) (s t : ℕ) :
    Population.DeterminedByData V 1 s
      (fun P => P.observedAtLeast t (t + 1) s (if t ≤ s then 1 else t + 1 - s)) ∧
    ∫ S, (P.observedAtLeast t (t + 1) s (if t ≤ s then 1 else t + 1 - s) S : ℝ) /
        tailProb (t + 1) (if t ≤ s then 1 else t + 1 - s) p ∂setBer(Set.univ, p) =
      P.numRelationships t (t + 1) := by
  have h := estimate_numRelationships (s := s) (t := t) (g := t + 1) P hp
    (d := if t ≤ s then 1 else t + 1 - s) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
  exact ⟨h.1, h.2.1⟩

end Goodman1961
