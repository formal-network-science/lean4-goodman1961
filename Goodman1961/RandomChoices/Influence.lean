module

public import Goodman1961.General.Interviewed
public import Goodman1961.RandomChoices.Relationships

/-!
# Section 5: influence scores in a population with random choices

For an individual, step minus one consists of those who name him, step minus two of the additional
individuals who name one of them, and so on. The expected proportion `Pr_k{i₁, …, i_s}` of the
individuals with given sizes of the steps minus `1, …, s` is computed, and with it the expected proportion
of the population interviewed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : I}

namespace Population

variable (P : Population V k)

/-- The individuals on the steps minus `0, …, t` of `i`, and those on step minus `t`: step minus `t + 1`
consists of the individuals who are on no step so far and name an individual on step minus `t`. -/
def minusSteps (i : V) : ℕ → Finset V × Finset V
  | 0 => ({i}, {i})
  | t + 1 =>
    ((minusSteps i t).1 ∪ Finset.univ.filter fun j =>
        j ∉ (minusSteps i t).1 ∧ ∃ u ∈ (minusSteps i t).2, u ∈ P.names j,
      Finset.univ.filter fun j => j ∉ (minusSteps i t).1 ∧ ∃ u ∈ (minusSteps i t).2, u ∈ P.names j)

/-- The additional individuals on step minus `t` of `i`; `i` himself is on step minus zero. -/
def minusStep (i : V) (t : ℕ) : Finset V := (P.minusSteps i t).2

/-- The proportion `b_k(i₁, …, i_s)` of the individuals whose step minus `t` consists of `i_t` additional
individuals, for `t = 1, …, s`. -/
noncomputable def profileProportion (s : ℕ) (m : Fin s → ℕ) : ℝ :=
  #(Finset.univ.filter fun i : V => ∀ t : Fin s, #(P.minusStep i (t + 1)) = m t) / Fintype.card V

end Population

namespace Population

variable (P : Population V k)

/-- The individuals on the steps minus `0, …, t` of `i`. -/
def minusWithin (i : V) (t : ℕ) : Finset V := (P.minusSteps i t).1

lemma minusWithin_zero (i : V) : P.minusWithin i 0 = {i} := rfl

lemma minusStep_zero (i : V) : P.minusStep i 0 = {i} := rfl

lemma minusStep_subset_minusWithin (i : V) (t : ℕ) : P.minusStep i t ⊆ P.minusWithin i t := by
  cases t with
  | zero => exact subset_rfl
  | succ t => exact Finset.subset_union_right

lemma mem_minusStep_succ' {i j : V} {t : ℕ} :
    j ∈ P.minusStep i (t + 1) ↔
      j ∉ P.minusWithin i t ∧ ∃ u ∈ P.minusStep i t, u ∈ P.names j := by
  simp [minusStep, minusSteps, minusWithin]

lemma minusWithin_succ (i : V) (t : ℕ) :
    P.minusWithin i (t + 1) = P.minusWithin i t ∪ P.minusStep i (t + 1) := rfl

lemma minusWithin_mono (i : V) {t t' : ℕ} (h : t ≤ t') : P.minusWithin i t ⊆ P.minusWithin i t' :=
  monotone_nat_of_le_succ (f := P.minusWithin i)
    (fun t => by rw [minusWithin_succ]; exact Finset.subset_union_left) h

/-- An individual who names somebody on the steps minus `0, …, t` is on the steps minus
`0, …, t + 1`. -/
lemma mem_minusWithin_succ {i j : V} {t : ℕ} :
    j ∈ P.minusWithin i (t + 1) ↔
      j ∈ P.minusWithin i t ∨ ∃ u ∈ P.minusWithin i t, u ∈ P.names j := by
  induction t generalizing j with
  | zero =>
    rw [minusWithin_succ, Finset.mem_union, mem_minusStep_succ', minusWithin_zero, minusStep_zero]
    tauto
  | succ t ih =>
    rw [minusWithin_succ, Finset.mem_union, mem_minusStep_succ']
    constructor
    · rintro (h | ⟨-, u, hu, hj⟩)
      · exact .inl h
      · exact .inr ⟨u, P.minusStep_subset_minusWithin i _ hu, hj⟩
    · rintro (h | ⟨u, hu, hj⟩)
      · exact .inl h
      · by_cases hj' : j ∈ P.minusWithin i (t + 1)
        · exact .inl hj'
        · refine .inr ⟨hj', u, ?_, hj⟩
          rw [minusWithin_succ, Finset.mem_union] at hu
          exact hu.resolve_left fun hu => hj' (ih.2 (.inr ⟨u, hu, hj⟩))

/-- Step minus `t + 1` consists of the individuals who are on none of the steps minus `0, …, t` and
name somebody who is on one of them. -/
lemma mem_minusStep_succ {i j : V} {t : ℕ} :
    j ∈ P.minusStep i (t + 1) ↔
      j ∉ P.minusWithin i t ∧ ∃ u ∈ P.minusWithin i t, u ∈ P.names j := by
  constructor
  · intro h
    obtain ⟨h1, u, hu, hj⟩ := P.mem_minusStep_succ'.1 h
    exact ⟨h1, u, P.minusStep_subset_minusWithin i t hu, hj⟩
  · rintro ⟨h1, h2⟩
    have h := P.mem_minusWithin_succ.2 (.inr h2)
    rw [minusWithin_succ, Finset.mem_union] at h
    exact h.resolve_left h1

omit [Fintype V] in
/-- The individuals on step `t + 1` from `j` are those on step `t` from somebody named by `j`. -/
private lemma mem_step_succ_left {i j : V} {t : ℕ} :
    i ∈ P.step j (t + 1) ↔ ∃ u ∈ P.names j, i ∈ P.step u t := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [mem_step_succ]
    simp_rw [ih, mem_step_succ]
    constructor
    · rintro ⟨v, ⟨u, hu, hv⟩, hi⟩
      exact ⟨u, hu, v, hv, hi⟩
    · rintro ⟨u, hu, v, hv, hi⟩
      exact ⟨v, ⟨u, hu, hv⟩, hi⟩

/-- The individuals on the steps minus `0, …, t` of `i` are those from whom `i` is within `t`
steps. -/
lemma mem_minusWithin {i j : V} {t : ℕ} : j ∈ P.minusWithin i t ↔ i ∈ P.within t j := by
  induction t generalizing j with
  | zero => simp [minusWithin_zero, eq_comm]
  | succ t ih =>
    simp_rw [mem_minusWithin_succ, ih, mem_within]
    constructor
    · rintro (⟨r, hr, hi⟩ | ⟨u, ⟨r, hr, hi⟩, hu⟩)
      · exact ⟨r, by omega, hi⟩
      · exact ⟨r + 1, by omega, P.mem_step_succ_left.2 ⟨u, hu, hi⟩⟩
    · rintro ⟨r, hr, hi⟩
      rcases r with _ | r
      · exact .inl ⟨0, by omega, hi⟩
      · obtain ⟨u, hu, hi⟩ := P.mem_step_succ_left.1 hi
        exact .inr ⟨u, ⟨r, by omega, hi⟩, hu⟩

/-- The steps minus `0, …, s` of `i` are disjoint, and step minus zero is `i` himself. -/
lemma card_minusWithin (i : V) (s : ℕ) :
    #(P.minusWithin i s) = 1 + ∑ t : Fin s, #(P.minusStep i (t + 1)) := by
  induction s with
  | zero => simp [minusWithin_zero]
  | succ s ih =>
    rw [minusWithin_succ, Finset.card_union_of_disjoint, ih, Fin.sum_univ_castSucc]
    · simp [add_assoc]
    · exact Finset.disjoint_right.2 fun j hj => (P.mem_minusStep_succ.1 hj).1

/-- The influence score of `i` is the number of the individuals on his steps minus `1, …, s`. -/
lemma influence_eq_sum (s : ℕ) (i : V) :
    P.influence s i = ∑ t : Fin s, #(P.minusStep i (t + 1)) := by
  have h : (Finset.univ.filter fun j => j ≠ i ∧ i ∈ P.within s j) =
      (P.minusWithin i s).erase i := by
    ext j
    simp [mem_minusWithin]
  rw [influence, h, Finset.card_erase_of_mem (P.mem_minusWithin.2 (P.self_mem_within s i)),
    card_minusWithin]
  omega

variable {P} in
/-- The steps minus `1, …, s + 1` of `i` depend only on the names given by the individuals who are
on them, once the others name nobody on the steps minus `0, …, s`. -/
private lemma minusSteps_congr {P' : Population V k} {i : V} {s : ℕ}
    (h1 : ∀ j ∈ P.minusWithin i (s + 1), P'.names j = P.names j)
    (h2 : ∀ j ∉ P.minusWithin i (s + 1), ∀ u ∈ P.minusWithin i s, u ∉ P'.names j) {t : ℕ}
    (ht : t ≤ s + 1) : P'.minusSteps i t = P.minusSteps i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (by omega)
    have hW : P'.minusWithin i t = P.minusWithin i t := congrArg Prod.fst ih'
    have hL : P'.minusStep i (t + 1) = P.minusStep i (t + 1) := by
      ext j
      rw [mem_minusStep_succ, mem_minusStep_succ, hW]
      by_cases hj : j ∈ P.minusWithin i (s + 1)
      · rw [h1 j hj]
      · refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨u, hu, huj⟩
          exact absurd huj (h2 j hj u (P.minusWithin_mono i (by omega) hu))
        · rintro ⟨u, hu, huj⟩
          exact absurd (P.mem_minusWithin_succ.2
            (.inr ⟨u, P.minusWithin_mono i (by omega : t ≤ s) hu, huj⟩)) hj
    refine Prod.ext ?_ hL
    change P'.minusWithin i (t + 1) = P.minusWithin i (t + 1)
    rw [minusWithin_succ, minusWithin_succ, hW, hL]

/-- The proportion of the individuals with given sizes of the steps is zero when these sizes are too
large for the population. -/
private lemma profileProportion_eq_zero {s : ℕ} {m : Fin s → ℕ} (hm : Fintype.card V ≤ ∑ t, m t) :
    P.profileProportion s m = 0 := by
  rw [profileProportion, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero, zero_div]
  intro i _ hi
  have h := P.card_minusWithin i s
  have h' : ∑ t : Fin s, #(P.minusStep i (t + 1)) = ∑ t, m t :=
    Finset.sum_congr rfl fun t _ => hi t
  rw [h'] at h
  have := Finset.card_le_univ (P.minusWithin i s)
  omega

end Population

/-- For `t ≥ 1`, the probability that an individual who is on none of the steps minus `0, …, t` names
nobody on step minus `t`, given that he names nobody on the earlier steps, where `a` is the number of
individuals on the steps minus `1, …, t - 1` and `b` the number on the steps minus `1, …, t`:
`C(N - 2 - b, k) / C(N - 2 - a, k)`. -/
noncomputable def avoidProb (N k a b : ℕ) : ℝ := ((N - 2 - b).choose k : ℝ) / (N - 2 - a).choose k

/-- The paper's `Pr_k{i₁, …, i_s}` for a population of `N` individuals. The factor of `i₁` is the binomial
probability with parameters `N - 1` and `k / (N - 1)`; the factor of `i_{t+1}` is the binomial probability
with parameters `N - 1 - i₁ - ⋯ - i_t` and
`1 - C(N - 2 - i₁ - ⋯ - i_t, k) / C(N - 2 - i₁ - ⋯ - i_{t-1}, k)`. -/
noncomputable def Prk (N k : ℕ) : (s : ℕ) → (Fin s → ℕ) → ℝ
  | 0, _ => 1
  | 1, m => (N - 1).choose (m 0) * ((k : ℝ) / (N - 1)) ^ m 0 *
      (1 - (k : ℝ) / (N - 1)) ^ (N - 1 - m 0)
  | s + 2, m =>
    Prk N k (s + 1) (fun t => m t.castSucc) *
      ((N - 1 - ∑ t : Fin (s + 1), m t.castSucc).choose (m (Fin.last (s + 1))) *
        (1 - avoidProb N k (∑ t : Fin s, m t.castSucc.castSucc) (∑ t : Fin (s + 1), m t.castSucc)) ^
          m (Fin.last (s + 1)) *
        avoidProb N k (∑ t : Fin s, m t.castSucc.castSucc) (∑ t : Fin (s + 1), m t.castSucc) ^
          (N - 1 - ∑ t : Fin (s + 2), m t))

section Law

omit [DecidableEq V] in
/-- The probability of an event is the sum over the values of a variable of the probabilities that
the event occurs with this value. -/
private lemma real_eq_sum_fiber {α : Type*} [Fintype α] (hk : k < Fintype.card V)
    (E : Set (Population V k)) (X : Population V k → α) :
    (randomChoices V k).real E = ∑ a, (randomChoices V k).real {P | P ∈ E ∧ X P = a} := by
  classical
  have := (randomChoices_apply hk).1
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext P
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun P ha hb => hab (ha.2.symm.trans hb.2)
  · exact fun _ _ => .of_discrete

omit [DecidableEq V] in
private lemma namesProb_univ (hk : k < Fintype.card V) (i : V) :
    namesProb k i Set.univ = 1 := by
  classical
  have h := randomChoices_real_forall_mem hk {i} fun _ => Set.univ
  have := (randomChoices_apply hk).1
  simpa using h.symm

omit [DecidableEq V] in
private lemma namesProb_add (i : V) (B C : Set (Finset V)) :
    namesProb k i (B ∩ C) + namesProb k i (B ∩ Cᶜ) = namesProb k i B := by
  rw [namesProb, namesProb, namesProb, ← add_div, ← Nat.cast_add, ← Set.ncard_union_eq _
    (Set.toFinite _) (Set.toFinite _)]
  · congr 3
    ext A
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  · exact Set.disjoint_left.2 fun A h1 h2 => h2.1.2 h1.1.2

/-- An individual who is not in `U` names nobody in `U` with probability
`C(N - 1 - #U, k) / C(N - 1, k)`. -/
private lemma namesProb_avoid {U : Finset V} {j : V} (hj : j ∉ U) :
    namesProb k j {A | A ⊆ Uᶜ} =
      ((Fintype.card V - 1 - #U).choose k : ℝ) / (Fintype.card V - 1).choose k := by
  rw [namesProb_subset, Finset.card_erase_of_mem (by simpa using hj), Finset.card_compl,
    Nat.sub_right_comm]

/-- Let `E` be an event under which each individual of `δ` gives names in a set `B`, and which
depends otherwise only on the names given by the individuals outside `δ`. Then the names given by
the individuals of `δ` are independent of one another and of `E`, under the condition `B`. -/
private lemma exists_factor (hk : k < Fintype.card V) (δ : Finset V) (E : Set (Population V k))
    (B : V → Set (Finset V)) (h1 : ∀ P ∈ E, ∀ j ∈ δ, P.names j ∈ B j)
    (h2 : ∀ P ∈ E, ∀ P' : Population V k, (∀ j ∉ δ, P'.names j = P.names j) →
      (∀ j ∈ δ, P'.names j ∈ B j) → P' ∈ E) :
    ∃ K : ℝ, ∀ C : V → Set (Finset V),
      (randomChoices V k).real {P | P ∈ E ∧ ∀ j ∈ δ, P.names j ∈ C j} =
        K * ∏ j ∈ δ, namesProb k j (B j ∩ C j) := by
  classical
  let ρ : Population V k → V → Finset V := fun P j => if j ∈ δ then ∅ else P.names j
  refine ⟨∑ r : V → Finset V,
    if ∃ P ∈ E, ρ P = r then ∏ j ∈ δᶜ, namesProb k j {r j} else 0, fun C => ?_⟩
  rw [real_eq_sum_fiber hk _ ρ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · obtain ⟨P₀, hP₀, rfl⟩ := hr
    have hset : {P : Population V k | P ∈ {P | P ∈ E ∧ ∀ j ∈ δ, P.names j ∈ C j} ∧ ρ P = ρ P₀} =
        {P | ∀ j ∈ (Finset.univ : Finset V),
          P.names j ∈ if j ∈ δ then B j ∩ C j else {ρ P₀ j}} := by
      ext P
      simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_imp_iff]
      constructor
      · rintro ⟨⟨hP, hC⟩, hρ⟩ j
        by_cases hj : j ∈ δ
        · simpa [hj] using ⟨h1 P hP j hj, hC j hj⟩
        · have := congrFun hρ j
          simpa [ρ, hj] using this
      · intro h
        have ha : ∀ j ∉ δ, P.names j = P₀.names j := fun j hj => by simpa [hj, ρ] using h j
        have hb : ∀ j ∈ δ, P.names j ∈ B j ∩ C j := fun j hj => by simpa [hj] using h j
        refine ⟨⟨h2 P₀ hP₀ P ha fun j hj => (hb j hj).1, fun j hj => (hb j hj).2⟩, ?_⟩
        funext j
        by_cases hj : j ∈ δ <;> simp [ρ, hj, ha]
    rw [hset, randomChoices_real_forall_mem hk Finset.univ
      fun j => if j ∈ δ then B j ∩ C j else {ρ P₀ j}, ← Finset.prod_mul_prod_compl δ, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_compl.1 hj)]
    · exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_left hj]
  · rw [zero_mul]
    have hset : {P : Population V k | P ∈ {P | P ∈ E ∧ ∀ j ∈ δ, P.names j ∈ C j} ∧ ρ P = r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun P hP => hr ⟨P, hP.1.1, hP.2⟩
    rw [hset, measureReal_empty]

/-- One step of the exploration. Let `U'' ⊆ U'`, and let `E` be an event under which the
individuals outside `U'` name nobody in `U''`, and which depends otherwise only on the names given
in `U'`. Under the condition `E`, the number of the individuals outside `U'` who name somebody in
`U'` is binomial: each does so with probability `1 - C(N - 1 - #U', k) / C(N - 1 - #U'', k)`,
independently. -/
private lemma prob_step (hk : k < Fintype.card V) (E : Set (Population V k)) {U'' U' : Finset V}
    (hU : U'' ⊆ U') (h1 : ∀ P ∈ E, ∀ j ∉ U', ∀ u ∈ U'', u ∉ P.names j)
    (h2 : ∀ P ∈ E, ∀ P' : Population V k, (∀ j ∈ U', P'.names j = P.names j) →
      (∀ j ∉ U', ∀ u ∈ U'', u ∉ P'.names j) → P' ∈ E) (m : ℕ) {q : ℝ}
    (hq : q = ((Fintype.card V - 1 - #U').choose k : ℝ) / (Fintype.card V - 1 - #U'').choose k) :
    (randomChoices V k).real
        {P | P ∈ E ∧ #(Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j) = m} =
      (randomChoices V k).real E * ((Fintype.card V - #U').choose m * (1 - q) ^ m *
        q ^ (Fintype.card V - #U' - m)) := by
  classical
  have havoid : ∀ (U A : Finset V), A ⊆ Uᶜ ↔ ∀ u ∈ U, u ∉ A := fun U A =>
    ⟨fun h u hu hA => Finset.mem_compl.1 (h hA) hu, fun h u hA =>
      Finset.mem_compl.2 fun hu => h u hu hA⟩
  obtain ⟨K, hK⟩ := exists_factor hk U'ᶜ E (fun _ => {A | A ⊆ U''ᶜ})
    (fun P hP j hj => (havoid _ _).2 (h1 P hP j (Finset.mem_compl.1 hj)))
    (fun P hP P' ha hb => h2 P hP P' (fun j hj => ha j (by simpa using hj))
      fun j hj => (havoid _ _).1 (hb j (Finset.mem_compl.2 hj)))
  set n := Fintype.card V - #U' with hn
  have hcard : #U'ᶜ = n := Finset.card_compl U'
  set c : ℝ := (((Fintype.card V - 1).choose k : ℕ) : ℝ) with hc
  have hc0 : 0 < c := choose_card_sub_one_pos hk
  set a : ℝ := ((Fintype.card V - 1 - #U'').choose k : ℝ) / c with ha
  set b : ℝ := ((Fintype.card V - 1 - #U').choose k : ℝ) / c with hb
  have hE : (randomChoices V k).real E = K * a ^ n := by
    have h := hK fun _ => Set.univ
    simp only [Set.mem_univ, implies_true, and_true, Set.ofPred_mem_eq, Set.inter_univ] at h
    rw [h, Finset.prod_congr rfl fun j hj => namesProb_avoid
      (fun hj' => Finset.mem_compl.1 hj (hU hj')), Finset.prod_const, hcard]
  have hbn : ∀ j ∈ U'ᶜ, namesProb k j ({A | A ⊆ U''ᶜ} ∩ {A | A ⊆ U'ᶜ}) = b := fun j hj => by
    have : ({A | A ⊆ U''ᶜ} ∩ {A | A ⊆ U'ᶜ} : Set (Finset V)) = {A | A ⊆ U'ᶜ} :=
      Set.inter_eq_right.2 fun A (hA : A ⊆ U'ᶜ) => hA.trans (Finset.compl_subset_compl.2 hU)
    rw [this, namesProb_avoid (Finset.mem_compl.1 hj)]
  have hab : ∀ j ∈ U'ᶜ, namesProb k j ({A | A ⊆ U''ᶜ} ∩ {A | A ⊆ U'ᶜ}ᶜ) = a - b := fun j hj => by
    have h := namesProb_add (k := k) j {A | A ⊆ U''ᶜ} {A | A ⊆ U'ᶜ}
    rw [hbn j hj, namesProb_avoid fun hj' => Finset.mem_compl.1 hj (hU hj')] at h
    linarith
  -- the probability that the individuals outside `U'` who name somebody in `U'` are those of `J`
  have hJ : ∀ J ∈ U'ᶜ.powersetCard m, (randomChoices V k).real {P | P ∈ E ∧ ∀ j ∈ U'ᶜ,
      P.names j ∈ if j ∈ J then {A | A ⊆ U'ᶜ}ᶜ else {A : Finset V | A ⊆ U'ᶜ}} =
        K * ((a - b) ^ m * b ^ (n - m)) := by
    intro J hJ
    obtain ⟨hJs, hJc⟩ := Finset.mem_powersetCard.1 hJ
    rw [hK]
    congr 1
    calc ∏ j ∈ U'ᶜ, namesProb k j ({A | A ⊆ U''ᶜ} ∩
          if j ∈ J then {A | A ⊆ U'ᶜ}ᶜ else {A : Finset V | A ⊆ U'ᶜ})
        = ∏ j ∈ U'ᶜ, if j ∈ J then a - b else b :=
          Finset.prod_congr rfl fun j hj => by
            split_ifs with h
            · exact hab j hj
            · exact hbn j hj
      _ = (a - b) ^ m * b ^ (n - m) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 hJs, hJc, ← Finset.sdiff_eq_filter,
            Finset.card_sdiff_of_subset hJs, hJc, hcard]
  have hsum : (randomChoices V k).real
      {P | P ∈ E ∧ #(Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j) = m} =
        n.choose m * (K * ((a - b) ^ m * b ^ (n - m))) := by
    rw [real_eq_sum_fiber hk _
        fun P => Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j,
      ← Finset.sum_subset (Finset.subset_univ (U'ᶜ.powersetCard m)), ← hcard,
      ← Finset.card_powersetCard, ← nsmul_eq_mul, ← Finset.sum_const]
    · refine Finset.sum_congr rfl fun J hJ' => ?_
      rw [← hcard] at hJ
      rw [← hJ J hJ']
      obtain ⟨hJs, hJc⟩ := Finset.mem_powersetCard.1 hJ'
      congr 1
      ext P
      simp only [Set.mem_ofPred_eq]
      have hmem : ∀ j, (P.names j ∈ if j ∈ J then {A | A ⊆ U'ᶜ}ᶜ else {A : Finset V | A ⊆ U'ᶜ}) ↔
          (j ∈ J ↔ ∃ u ∈ U', u ∈ P.names j) := fun j => by
        have := havoid U' (P.names j)
        by_cases hj : j ∈ J
        · simp [hj, this]
        · simp [hj, this]
      simp_rw [hmem]
      constructor
      · rintro ⟨⟨hP, -⟩, rfl⟩
        exact ⟨hP, fun j hj => by simp [Finset.mem_compl.1 hj]⟩
      · rintro ⟨hP, h⟩
        have hset : (Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j) = J := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hj, hu⟩
            exact (h j (Finset.mem_compl.2 hj)).2 hu
          · intro hj
            exact ⟨Finset.mem_compl.1 (hJs hj), (h j (hJs hj)).1 hj⟩
        exact ⟨⟨hP, by rw [hset, hJc]⟩, hset⟩
    · intro J _ hJ'
      have hset : {P : Population V k | P ∈ {P | P ∈ E ∧ #(Finset.univ.filter fun j =>
          j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j) = m} ∧
            (Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j) = J} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro P ⟨⟨-, hm⟩, rfl⟩
        exact hJ' (Finset.mem_powersetCard.2 ⟨fun j hj =>
          Finset.mem_compl.2 (Finset.mem_filter.1 hj).2.1, hm⟩)
      rw [hset, measureReal_empty]
  rw [hsum, hE]
  have hqab : q = b / a := by
    rw [hq, ha, hb, div_div_div_cancel_right₀ hc0.ne']
  by_cases hmn : n < m
  · simp [Nat.choose_eq_zero_of_lt hmn]
  push Not at hmn
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      have h3 : ((Fintype.card V - 1 - #U'').choose k : ℝ) = 0 := by
        rcases div_eq_zero_iff.1 ha0 with h | h
        · exact h
        · exact absurd h hc0.ne'
      have h4 : (Fintype.card V - 1 - #U').choose k ≤ (Fintype.card V - 1 - #U'').choose k :=
        Nat.choose_le_choose k (by have := Finset.card_le_card hU; omega)
      have h5 : (Fintype.card V - 1 - #U'').choose k = 0 := by exact_mod_cast h3
      have h6 : (Fintype.card V - 1 - #U').choose k = 0 := by omega
      rw [hb, h6, Nat.cast_zero, zero_div]
    rw [ha0, hb0, sub_zero, ← pow_add, Nat.add_sub_cancel' hmn]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · obtain rfl : m = 0 := by omega
      simp [h0]
    · simp [h0.ne']
  · have e1 : a ^ n = a ^ m * a ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
    have e2 : (a - b) ^ m = a ^ m * (1 - b / a) ^ m := by
      rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ b ha0]
    have e3 : b ^ (n - m) = a ^ (n - m) * (b / a) ^ (n - m) := by
      rw [← mul_pow, mul_div_cancel₀ b ha0]
    rw [hqab, e1, e2, e3]
    ring

/-- For an individual `i`, the probability that his steps minus `1, …, s` have the sizes `m`. The
steps are explored one after the other: given the first ones, the size of the next is binomial. -/
private lemma prob_profile (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) (i : V) :
    ∀ (s : ℕ) (m : Fin s → ℕ), (randomChoices V k).real
      {P | ∀ t : Fin s, #(P.minusStep i (t + 1)) = m t} = Prk (Fintype.card V) k s m
  | 0, m => by
    have := (randomChoices_apply hk).1
    simp [Prk]
  | 1, m => by
    have := (randomChoices_apply hk).1
    have hq : 1 - (k : ℝ) / (Fintype.card V - 1) =
        ((Fintype.card V - 1 - #({i} : Finset V)).choose k : ℝ) /
          (Fintype.card V - 1 - #(∅ : Finset V)).choose k := by
      obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
      have h := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℝ) * (n + 1) = (n + 1).choose k * (n + 1 - k) := by
        have h2 : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h2]
        exact_mod_cast h
      have h0 : ((n + 1).choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      rw [hn, Finset.card_singleton, Finset.card_empty, eq_div_iff (by simpa using h0)]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, show n + 2 - 1 = n + 1 from rfl]
      push_cast
      have h1 : (n : ℝ) + 2 - 1 = n + 1 := by ring
      rw [h1]
      field_simp
      linarith
    have h := prob_step hk Set.univ (Finset.empty_subset {i}) (by simp) (by simp) (m 0) hq
    have hset : {P : Population V k | ∀ t : Fin 1, #(P.minusStep i (t + 1)) = m t} =
        {P | P ∈ Set.univ ∧ #(Finset.univ.filter fun j => j ∉ ({i} : Finset V) ∧
          ∃ u ∈ ({i} : Finset V), u ∈ P.names j) = m 0} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Fin.forall_fin_one]
      have : P.minusStep i (((0 : Fin 1) : ℕ) + 1) = Finset.univ.filter fun j =>
          j ∉ ({i} : Finset V) ∧ ∃ u ∈ ({i} : Finset V), u ∈ P.names j := by
        ext j
        rw [P.mem_minusStep_succ]
        simp [Population.minusWithin_zero]
      rw [this]
    rw [hset, h, Prk, probReal_univ, one_mul, Finset.card_singleton, sub_sub_cancel]
  | s + 2, m => by
    set κ : ℝ := (Fintype.card V - 1 - ∑ t : Fin (s + 1), m t.castSucc).choose
        (m (Fin.last (s + 1))) *
      (1 - avoidProb (Fintype.card V) k (∑ t : Fin s, m t.castSucc.castSucc)
        (∑ t : Fin (s + 1), m t.castSucc)) ^ m (Fin.last (s + 1)) *
      avoidProb (Fintype.card V) k (∑ t : Fin s, m t.castSucc.castSucc)
        (∑ t : Fin (s + 1), m t.castSucc) ^
          (Fintype.card V - 1 - ∑ t : Fin (s + 2), m t) with hκ
    rw [Prk, ← hκ, ← prob_profile hk hN i (s + 1) fun t => m t.castSucc,
      real_eq_sum_fiber hk {P | ∀ t : Fin (s + 1), #(P.minusStep i (t + 1)) = m t.castSucc}
        fun P => (P.minusWithin i s, P.minusWithin i (s + 1)),
      real_eq_sum_fiber hk {P | ∀ t : Fin (s + 2), #(P.minusStep i (t + 1)) = m t}
        fun P => (P.minusWithin i s, P.minusWithin i (s + 1)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => ?_
    obtain ⟨U'', U'⟩ := U
    set E : Set (Population V k) := {P | P ∈ {P : Population V k | ∀ t : Fin (s + 1),
      #(P.minusStep i (t + 1)) = m t.castSucc} ∧
        (P.minusWithin i s, P.minusWithin i (s + 1)) = (U'', U')} with hE
    rcases E.eq_empty_or_nonempty with h0 | ⟨P₀, hP₀, hU₀⟩
    · have hset : {P : Population V k | P ∈ {P : Population V k | ∀ t : Fin (s + 2),
          #(P.minusStep i (t + 1)) = m t} ∧
            (P.minusWithin i s, P.minusWithin i (s + 1)) = (U'', U')} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun P hP => ?_
        have : P ∈ E := ⟨fun t => hP.1 t.castSucc, hP.2⟩
        rw [h0] at this
        exact this
      rw [hset, h0, measureReal_empty, zero_mul]
    obtain ⟨hU'', hU'⟩ := Prod.ext_iff.1 hU₀
    dsimp only at hU'' hU'
    have hc'' : #U'' = 1 + ∑ t : Fin s, m t.castSucc.castSucc := by
      rw [← hU'', P₀.card_minusWithin]
      congr 1
      exact Finset.sum_congr rfl fun t _ => hP₀ t.castSucc
    have hc' : #U' = 1 + ∑ t : Fin (s + 1), m t.castSucc := by
      rw [← hU', P₀.card_minusWithin]
      congr 1
      exact Finset.sum_congr rfl fun t _ => hP₀ t
    have hstep := prob_step hk E (U'' := U'') (U' := U')
      (by rw [← hU'', ← hU']; exact P₀.minusWithin_mono i s.le_succ) ?_ ?_ (m (Fin.last (s + 1)))
      (q := avoidProb (Fintype.card V) k (∑ t : Fin s, m t.castSucc.castSucc)
        (∑ t : Fin (s + 1), m t.castSucc)) ?_
    · have hset : {P : Population V k | P ∈ {P : Population V k | ∀ t : Fin (s + 2),
          #(P.minusStep i (t + 1)) = m t} ∧
            (P.minusWithin i s, P.minusWithin i (s + 1)) = (U'', U')} =
          {P | P ∈ E ∧ #(Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j) =
            m (Fin.last (s + 1))} := by
        ext P
        have hlast : P.minusWithin i (s + 1) = U' → P.minusStep i (s + 1 + 1) =
            Finset.univ.filter fun j => j ∉ U' ∧ ∃ u ∈ U', u ∈ P.names j := by
          rintro rfl
          ext j
          rw [P.mem_minusStep_succ]
          simp
        simp only [hE, Set.mem_ofPred_eq, Prod.mk.injEq]
        rw [Fin.forall_fin_succ']
        constructor
        · rintro ⟨⟨ha, hb⟩, hc, hd⟩
          refine ⟨⟨ha, hc, hd⟩, ?_⟩
          rw [← hlast hd]
          exact hb
        · rintro ⟨⟨ha, hc, hd⟩, hb⟩
          refine ⟨⟨ha, ?_⟩, hc, hd⟩
          rw [← hlast hd] at hb
          exact hb
      rw [hset, hstep, hκ, hc', Nat.sub_add_eq, Fin.sum_univ_castSucc (n := s + 1), Nat.sub_add_eq]
    · rintro P ⟨-, hP⟩ j hj u hu huj
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hP
      dsimp only at h1 h2
      rw [← h2] at hj
      rw [← h1] at hu
      exact hj (P.mem_minusWithin_succ.2 (.inr ⟨u, hu, huj⟩))
    · rintro P ⟨hP, hPU⟩ P' ha hb
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hPU
      dsimp only at h1 h2
      rw [← h2] at ha hb
      rw [← h1] at hb
      have key : ∀ t ≤ s + 1, P'.minusSteps i t = P.minusSteps i t := fun t ht =>
        Population.minusSteps_congr ha hb ht
      refine ⟨fun t => ?_, ?_⟩
      · rw [← hP t]
        exact congrArg (fun x => #x.2) (key (t + 1) (by omega))
      · have e1 : P'.minusWithin i s = P.minusWithin i s := congrArg Prod.fst (key s s.le_succ)
        have e2 : P'.minusWithin i (s + 1) = P.minusWithin i (s + 1) :=
          congrArg Prod.fst (key (s + 1) le_rfl)
        rw [e1, e2, hPU]
    · rw [avoidProb, hc', hc'']
      congr 3 <;> omega

end Law

/-- The influence score is the number of the individuals on the steps minus `1, …, s`, so its
distribution is obtained by summing over the sizes of these steps. -/
private lemma sum_profileProportion_aux (P : Population V k) (s i : ℕ) :
    ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) i, P.profileProportion s m =
      P.influenceProportion s i := by
  simp only [Population.profileProportion, Population.influenceProportion]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v (t : Fin s) => #(P.minusStep v (t + 1)))
    (t := Finset.piAntidiag (Finset.univ : Finset (Fin s)) i)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.influence_eq_sum, funext_iff]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl fun t _ => h t]
    exact (Finset.mem_piAntidiag.1 hm).1
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      P.influence_eq_sum] at hv
    simp [hv]

/-- The expected proportion of the individuals with given sizes of the steps is the probability
that a specified individual has them, which is the same for all the individuals. -/
private lemma integral_profileProportion_aux (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V)
    (s : ℕ) (m : Fin s → ℕ) :
    ∫ P, P.profileProportion s m ∂randomChoices V k = Prk (Fintype.card V) k s m := by
  simp only [Population.profileProportion]
  rw [integral_div, integral_randomChoices_card Finset.univ
    (fun (P : Population V k) i => ∀ t : Fin s, #(P.minusStep i (t + 1)) = m t) hk,
    Finset.sum_congr rfl fun i _ => prob_profile hk hN i s m, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (by omega : Fintype.card V ≠ 0)

/-- The expected proportion of the population interviewed, from the expected proportions of the
individuals with the different influence scores. -/
private lemma integral_proportion_aux (hk : k < Fintype.card V) (s : ℕ) :
    ∫ P, ∫ S, ((P.interviewed S s).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - ∑ i ∈ Finset.range (Fintype.card V), (1 - (p : ℝ)) ^ (i + 1) *
        ∫ P, P.influenceProportion s i ∂randomChoices V k := by
  have := (randomChoices_apply hk).1
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have h : ∀ P : Population V k,
      ∫ S, ((P.interviewed S s).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p) =
        1 - ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ (i + 1) * P.influenceProportion s i := fun P => by
    rw [integral_div, (integral_interviewed P s).2, mul_div_cancel_left₀ _ hN]
  simp_rw [h]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp [integral_const_mul]

/-- **Section 5** (`s5:b1`). When each individual names `k` others at random, the expected proportion of the
individuals who are named by `i` different individuals is the binomial probability `Pr_{1k}{i}` with
parameters `N - 1` and `k / (N - 1)`. -/
theorem integral_influenceProportion_one (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) (i : ℕ) :
    ∫ P, P.influenceProportion 1 i ∂randomChoices V k =
      (Fintype.card V - 1).choose i * ((k : ℝ) / (Fintype.card V - 1)) ^ i *
        (1 - (k : ℝ) / (Fintype.card V - 1)) ^ (Fintype.card V - 1 - i) := by
  have h : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) i = {fun _ => i} := by
    ext m
    simp [funext_iff]
  simp_rw [← sum_profileProportion_aux, h, Finset.sum_singleton]
  rw [integral_profileProportion_aux hk hN, Prk]

/-- **Section 5** (`s5:prop1`). The expected proportion of the population interviewed when a one stage `k`
name snowball sample is drawn, in its four forms. -/
theorem integral_proportion_one_stage (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - ∑ i ∈ Finset.range (Fintype.card V), (1 - (p : ℝ)) ^ (i + 1) *
        ((Fintype.card V - 1).choose i * ((k : ℝ) / (Fintype.card V - 1)) ^ i *
          (1 - (k : ℝ) / (Fintype.card V - 1)) ^ (Fintype.card V - 1 - i)) ∧
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * ((1 - p) * ((k : ℝ) / (Fintype.card V - 1)) + 1 -
        (k : ℝ) / (Fintype.card V - 1)) ^ (Fintype.card V - 1) ∧
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * (1 - (p : ℝ) * k / (Fintype.card V - 1)) ^ (Fintype.card V - 1) ∧
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
        (1 - (k : ℝ) / (Fintype.card V - 1)) ^ i * (Fintype.card V - 1).choose i * (p : ℝ) ^ i *
          (1 - p) ^ (Fintype.card V - 1 - i) := by
  set b : ℝ := (k : ℝ) / (Fintype.card V - 1) with hb
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have h1 := integral_proportion_aux (p := p) hk 1
  rw [Finset.sum_congr rfl fun i _ => by rw [integral_influenceProportion_one hk hN i]] at h1
  have h2 : ∑ i ∈ Finset.range (Fintype.card V), (1 - (p : ℝ)) ^ (i + 1) *
      ((Fintype.card V - 1).choose i * b ^ i * (1 - b) ^ (Fintype.card V - 1 - i)) =
        (1 - p) * ((1 - p) * b + 1 - b) ^ (Fintype.card V - 1) := by
    rw [hn, Nat.add_sub_cancel, add_sub_assoc, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  have h3 : (1 - (p : ℝ)) * b + 1 - b = 1 - p * k / (Fintype.card V - 1) := by
    rw [hb]; ring
  have h4 : (1 - (p : ℝ)) * b + 1 - b = (1 - b) * p + (1 - p) := by ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1, h2]
  · rw [h1, h2, h3]
  · rw [h1, h2, h4, hn, Nat.add_sub_cancel, add_pow]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring

/-- **Section 5** (`s5:sum-profile`). `∑_{i₁ + ⋯ + i_s = i} b_k(i₁, …, i_s) = b_{sk}(i)`: the influence score of
an individual is the number of individuals on his steps minus `1, …, s`. -/
theorem sum_profileProportion (P : Population V k) (s i : ℕ) :
    ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) i, P.profileProportion s m =
      P.influenceProportion s i := by
  exact sum_profileProportion_aux P s i

/-- **Section 5** (`s5:prop`). The expected proportion of the population interviewed when an `s` stage `k` name
snowball sample is drawn is `1 - (1 - p) ∑ (1 - p) ^ (i₁ + ⋯ + i_s) E b_k(i₁, …, i_s)`. The sum is over all
`i₁, …, i_s < N`: the other terms are zero. -/
theorem integral_proportion (hk : k < Fintype.card V) (s : ℕ) :
    ∫ P, ∫ S, ((P.interviewed S s).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range (Fintype.card V),
        (1 - (p : ℝ)) ^ (∑ t, m t) * ∫ P, P.profileProportion s m ∂randomChoices V k := by
  rw [integral_proportion_aux hk, Finset.mul_sum]
  congr 1
  have h0 : ∀ m : Fin s → ℕ, Fintype.card V ≤ ∑ t, m t →
      ∫ P, P.profileProportion s m ∂randomChoices V k = 0 := fun m hm => by
    simp [Population.profileProportion_eq_zero _ hm]
  rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset _)
      fun m : Fin s → ℕ => ∑ t, m t < Fintype.card V,
    Finset.sum_eq_zero (s := Finset.filter (fun m => ¬_) _), add_zero,
    ← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin s → ℕ => ∑ t, m t)
      (t := Finset.range (Fintype.card V)) (by simp)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hset : ((Fintype.piFinset fun _ : Fin s => Finset.range (Fintype.card V)).filter
        fun m => ∑ t, m t < Fintype.card V).filter (fun m => ∑ t, m t = i) =
          Finset.piAntidiag Finset.univ i := by
      ext m
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
      refine ⟨fun h => h.2, fun h => ⟨⟨fun t => ?_, h ▸ Finset.mem_range.1 hi⟩, h⟩⟩
      exact (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_lt
        (h ▸ Finset.mem_range.1 hi)
    rw [hset]
    simp_rw [← sum_profileProportion_aux]
    have := (randomChoices_apply hk).1
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_piAntidiag.1 hm).1]
    ring
  · intro m hm
    rw [h0 m (not_lt.1 (Finset.mem_filter.1 hm).2)]
    simp

/-- **Section 5** (`s5:Pr`). The expected value of `b_k(i₁, …, i_s)` is `Pr_k{i₁, …, i_s}`. -/
theorem integral_profileProportion (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) (s : ℕ)
    (m : Fin s → ℕ) :
    ∫ P, P.profileProportion s m ∂randomChoices V k = Prk (Fintype.card V) k s m := by
  exact integral_profileProportion_aux hk hN s m

/-- `C(n - i, k) / C(n, k) = (n - k) ^ [i] / n ^ [i]`. -/
private lemma choose_div_choose {n k i : ℕ} (h : k + i ≤ n) :
    ((n - i).choose k : ℝ) / n.choose k = ((n - k).descFactorial i : ℝ) / n.descFactorial i := by
  have h1 := Nat.choose_mul (n := n) (Nat.le_add_right i k)
  have h2 := Nat.choose_mul (n := n) (Nat.le_add_left k i)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add, h1] at h2
  have h3 : ((n.choose k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h4 : ((n.descFactorial i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  rw [div_eq_div_iff h3 h4, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  have h5 : (n.choose i : ℝ) * (n - i).choose k = n.choose k * (n - k).choose i := by
    exact_mod_cast h2
  push_cast
  linear_combination (i ! : ℝ) * h5

/-- **Section 5** (`s5:Pr-2`, `s5:Pr-3`). The formulas for `s = 2` and `s = 3`, with the descending factorials
`x ^ [i] = x! / (x - i)!`, for `N` large enough for them to have a meaning. -/
theorem Prk_two_three (N k i₁ i₂ i₃ : ℕ) (hN : 2 + k + i₁ + i₂ ≤ N) :
    Prk N k 2 ![i₁, i₂] = Prk N k 1 ![i₁] * (N - 1 - i₁).choose i₂ *
        (1 - ((N - 2 - k).descFactorial i₁ : ℝ) / (N - 2).descFactorial i₁) ^ i₂ *
        (((N - 2 - k).descFactorial i₁ : ℝ) / (N - 2).descFactorial i₁) ^ (N - 1 - i₁ - i₂) ∧
      Prk N k 3 ![i₁, i₂, i₃] = Prk N k 2 ![i₁, i₂] * (N - 1 - i₁ - i₂).choose i₃ *
        (1 - ((N - 2 - i₁ - k).descFactorial i₂ : ℝ) / (N - 2 - i₁).descFactorial i₂) ^ i₃ *
        (((N - 2 - i₁ - k).descFactorial i₂ : ℝ) / (N - 2 - i₁).descFactorial i₂) ^
          (N - 1 - i₁ - i₂ - i₃) := by
  have h1 := choose_div_choose (n := N - 2) (k := k) (i := i₁) (by omega)
  have h2 := choose_div_choose (n := N - 2 - i₁) (k := k) (i := i₂) (by omega)
  constructor
  · rw [← h1]
    simp [Prk, avoidProb, Fin.sum_univ_succ, Nat.sub_add_eq, mul_assoc]
  · rw [← h2]
    simp [Prk, avoidProb, Fin.sum_univ_succ, Nat.sub_add_eq, mul_assoc]

end Goodman1961
