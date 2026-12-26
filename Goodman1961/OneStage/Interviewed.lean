module

public import Goodman1961.OneStage.KnownSize
public import Goodman1961.General.Comparison

/-!
# Section 2: the number of individuals interviewed, and samples without stages

Theorem 2: in a one stage one name sample the expected number of individuals interviewed is at most
`N p (2 - p)`, and this bound is attained. A one stage sample is then compared with a sample without
stages (`s = 0`) whose expected size is the maximum expected number interviewed in the first:
the variance of the estimator of `M₁₁` is at least twice as large for the second.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

/-- An individual is in the first stage when he is not in the initial sample and is named by one of
its individuals. These events are independent, with the probabilities `q` and `1 - q ^ i`, where `i`
is the number of the individuals who name him. -/
private lemma measureReal_mem_stage_one (j : V) :
    setBer(Set.univ, p).real {S : Set V | j ∈ P.stage S 1} =
      (1 - p) * (1 - (1 - (p : ℝ)) ^ P.influence 1 j) := by
  set B : Finset V := {i | i ≠ j ∧ j ∈ P.within 1 i} with hBdef
  have hB : #B = P.influence 1 j := rfl
  have hd : Pairwise (Function.onFun Disjoint ![({j} : Finset V), B]) := by
    have h : Disjoint ({j} : Finset V) B := by simp [hBdef]
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | exact h
        | exact h.symm
  have h0 (n : ℕ) : ∫ x, (0 : ℝ) ^ x ∂Bin(n, p) = (1 - (p : ℝ)) ^ n := by
    rw [integral_pow_binomial]; simp
  have h := integral_prod_ncard_inter (p := p) hd ![fun x => 0 ^ x, fun x => 1 - 0 ^ x]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_singleton,
    h0, pow_one, hB] at h
  rw [integral_sub (integrable_const _) (integrable_binomial _), h0] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [← h, ← integral_indicator_one (MeasurableSet.of_discrete (α := Set V))]
  refine integral_congr_ae (.of_forall fun S => ?_)
  have h1 : (((({j} : Finset V) : Set V) ∩ S).ncard = 0) ↔ j ∉ S := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Finset.coe_singleton, Set.singleton_inter_eq_empty]
  have h2 : (((B : Set V) ∩ S).ncard = 0) ↔ ¬ ∃ i ∈ S, j ∈ P.names i := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    push Not
    refine forall_congr' fun i => ?_
    simp only [hBdef, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, P.within_succ, P.within_zero, zero_add, P.step_one, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · exact fun h hi hj => h ⟨⟨fun e => P.notMem_names i (e ▸ hj), .inr hj⟩, hi⟩
    · rintro h ⟨⟨hij, hj | hj⟩, hi⟩
      · exact hij hj.symm
      · exact h hi hj
  have h3 : j ∈ P.stage S 1 ↔ j ∉ S ∧ ∃ i ∈ S, j ∈ P.names i := by
    rw [P.stage_succ]; rfl
  change Set.indicator {S : Set V | j ∈ P.stage S 1} 1 S =
    0 ^ (((({j} : Finset V) : Set V) ∩ S).ncard) * (1 - 0 ^ ((B : Set V) ∩ S).ncard)
  by_cases hj : j ∈ S
  · have hst : S ∉ {S : Set V | j ∈ P.stage S 1} := fun h => (h3.1 h).1 hj
    rw [Set.indicator_of_notMem hst, zero_pow fun e => h1.1 e hj, zero_mul]
  by_cases hi : ∃ i ∈ S, j ∈ P.names i
  · have hst : S ∈ {S : Set V | j ∈ P.stage S 1} := h3.2 ⟨hj, hi⟩
    rw [Set.indicator_of_mem hst, h1.2 hj, zero_pow fun e => h2.1 e hi]
    simp
  · have hst : S ∉ {S : Set V | j ∈ P.stage S 1} := fun h => hi (h3.1 h).2
    rw [Set.indicator_of_notMem hst, h1.2 hj, h2.2 hi]
    simp

/-- **Section 2** (`s2:interview`). The expected number of individuals interviewed in a one stage
one name sample is the sum of the expected numbers of individuals in the random sample and in the
first stage, in its three forms, where `b₁₁(i)` is the proportion of the individuals who are named
by `i` different individuals. -/
theorem one_stage_integral_interviewed :
    ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) +
          ∫ S, ((P.stage S 1).ncard : ℝ) ∂setBer(Set.univ, p) ∧
      ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) = Fintype.card V * p ∧
      ∫ S, ((P.stage S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ i) * P.influenceProportion 1 i ∧
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ (i + 1)) * P.influenceProportion 1 i ∧
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ i * P.influenceProportion 1 i) := by
  have hn : ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) = Fintype.card V * p :=
    (integral_sample_size P).2.1
  have hstage : ∫ S, ((P.stage S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
      Fintype.card V * (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
        (1 - (1 - (p : ℝ)) ^ i) * P.influenceProportion 1 i := by
    have h : ∀ S : Set V, ((P.stage S 1).ncard : ℝ) =
        ∑ j, {S : Set V | j ∈ P.stage S 1}.indicator 1 S := by
      intro S
      classical
      rw [Set.ncard_eq_toFinset_card']
      simp [Set.indicator_apply, Set.toFinset]
    simp_rw [h]
    rw [integral_finsetSum _ fun j _ => integrable_of_finite' _]
    simp_rw [integral_indicator_one (MeasurableSet.of_discrete (α := Set V)),
      measureReal_mem_stage_one]
    rw [← Finset.mul_sum, sum_comp_influence P 1 fun i => 1 - (1 - (p : ℝ)) ^ i]
    ring
  have hsum : ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
      ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) +
        ∫ S, ((P.stage S 1).ncard : ℝ) ∂setBer(Set.univ, p) := by
    rw [← integral_add (integrable_of_finite' _) (integrable_of_finite' _)]
    congr 1; ext S
    rw [P.interviewed_succ, Population.interviewed_zero, Set.ncard_union_eq _ S.toFinite
      (Set.toFinite _)]
    · push_cast; rfl
    · rw [P.stage_succ]
      exact Set.disjoint_left.2 fun j hj hj' => hj'.1 hj
  refine ⟨hsum, hn, hstage, ?_, ?_⟩ <;> rw [hsum, hn, hstage]
  all_goals
    rcases isEmpty_or_nonempty V with hV | hV
    · simp
    have hb := sum_influenceProportion P 1
    simp only [sub_mul, one_mul, pow_succ', mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hb]
    ring

/-- **Section 2** (`s2:sum-b`). `b₁₁(i)` is the proportion of the individuals who are named by `i`
different individuals; these proportions sum to one, and their mean is one. -/
theorem one_stage_influenceProportion [Nonempty V] :
    (∀ i : V, P.influence 1 i = #(Finset.univ.filter fun j => i ∈ P.names j)) ∧
      ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion 1 i = 1 ∧
      ∑ i ∈ Finset.range (Fintype.card V), i * P.influenceProportion 1 i = 1 := by
  have h1 (i : V) : P.influence 1 i = #(Finset.univ.filter fun j => i ∈ P.names j) := by
    rw [Population.influence]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.within_succ, P.within_zero,
      Finset.mem_union, Finset.mem_singleton, zero_add, P.step_one]
    constructor
    · rintro ⟨hj, h | h⟩
      · exact absurd h.symm hj
      · exact h
    · intro h
      exact ⟨fun hj => P.notMem_names i (hj ▸ h), Or.inr h⟩
  refine ⟨h1, sum_influenceProportion P 1, ?_⟩
  have hN : (Fintype.card V : ℝ) ≠ 0 := by simp
  have h2 : ∑ i, P.influence 1 i = Fintype.card V := by
    simp only [h1, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [P.card_names]
  have h3 := sum_comp_influence P 1 fun i => (i : ℝ)
  rw [← Nat.cast_sum, h2] at h3
  exact mul_left_cancel₀ hN (h3.symm.trans (mul_one _).symm)

/-- **Theorem 2** (`thm:2`), the bound for the population of the individuals of any finite type. -/
theorem one_stage_integral_interviewed_le :
    ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) ≤
      Fintype.card V * (1 - (1 - (p : ℝ)) ^ 2) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Set.eq_empty_of_isEmpty]
  obtain ⟨-, h1, h2⟩ := one_stage_influenceProportion P
  have h := pow_le_sum_pow_mul (c := 1) (fun i _ => influenceProportion_nonneg P 1 i) h1
    (by rw [h2, Nat.cast_one]) p
  rw [pow_one] at h
  rw [(one_stage_integral_interviewed P).2.2.2.2]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 p.2.2)
  linarith

/-- **Theorem 2** (`thm:2`). For all `N > 1`, the expected number of individuals interviewed is not
greater than `N p (2 - p) = N (1 - (1 - p) ^ 2)`. -/
theorem theorem2 {N : ℕ} (P : Population (Fin N) 1) (p : I) :
    ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) ≤ N * p * (2 - p) ∧
      (N : ℝ) * p * (2 - p) = N * (1 - (1 - (p : ℝ)) ^ 2) := by
  have h : (N : ℝ) * p * (2 - p) = N * (1 - (1 - (p : ℝ)) ^ 2) := by ring
  refine ⟨?_, h⟩
  have h1 := one_stage_integral_interviewed_le (p := p) P
  rw [Fintype.card_fin] at h1
  rw [h]
  exact h1

/-- **Section 2** (`s2:attained`). The bound of Theorem 2 is attained when `b₁₁(1) = 1`, which
occurs if each individual is named by exactly one individual; for each `N > 1` there is such a
population. Thus the bound is the maximum expected number of individuals interviewed. -/
theorem theorem2_attained {N : ℕ} (hN : 1 < N) (p : I) :
    (∀ P : Population (Fin N) 1, P.influenceProportion 1 1 = 1 →
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) = N * p * (2 - p)) ∧
    (∀ P : Population (Fin N) 1, (∀ i, #(Finset.univ.filter fun j => i ∈ P.names j) = 1) →
      P.influenceProportion 1 1 = 1) ∧
    (∃ P : Population (Fin N) 1, ∀ i, #(Finset.univ.filter fun j => i ∈ P.names j) = 1) ∧
    IsGreatest {e : ℝ | ∃ P : Population (Fin N) 1,
        e = ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p)} (N * p * (2 - p)) := by
  have h1 (P : Population (Fin N) 1) (hP : P.influenceProportion 1 1 = 1) :
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) = N * p * (2 - p) := by
    have : NeZero N := ⟨by omega⟩
    have h1 : 1 ∈ Finset.range (Fintype.card (Fin N)) := by simpa using hN
    rw [(one_stage_integral_interviewed P).2.2.2.2,
      Finset.sum_eq_single_of_mem 1 h1 fun i hi hi1 => by
      rw [influenceProportion_eq_zero_of_eq_one P hP h1 hi hi1, mul_zero], hP, Fintype.card_fin]
    ring
  have h2 (P : Population (Fin N) 1) (hP : ∀ i, #(Finset.univ.filter fun j => i ∈ P.names j) = 1) :
      P.influenceProportion 1 1 = 1 := by
    have : NeZero N := ⟨by omega⟩
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [Population.influenceProportion, Finset.filter_true_of_mem fun i _ => by
      rw [(one_stage_influenceProportion P).1, hP], Finset.card_univ, Fintype.card_fin,
        div_self hN']
  have h3 : ∃ P : Population (Fin N) 1, ∀ i, #(Finset.univ.filter fun j => i ∈ P.names j) = 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    refine ⟨⟨fun i => {i + 1}, fun i => by simp, fun i => by simp⟩, fun i => ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨i - 1, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := h3
    exact ⟨P, (h1 P (h2 P hP)).symm⟩
  · rintro _ ⟨P, rfl⟩
    exact (theorem2 P p).1

/-- **Section 2** (`s2:invert`). When the maximum expected number of individuals interviewed is
specified as `N f`, the appropriate value of `p` is `1 - (1 - f) ^ (1 / 2)`. -/
theorem one_stage_eq_one_sub_sqrt {p f : ℝ} (hp : p ≤ 1) (hf : f = 1 - (1 - p) ^ 2) :
    p = 1 - √(1 - f) := by
  rw [hf, sub_sub_cancel, Real.sqrt_sq (by linarith)]
  ring

private lemma observed_no_stage (S : Set V) : P.observed 1 2 0 S 2 = P.observed 1 2 1 S 2 := by
  classical
  rw [P.observed_eq (g := 2) (t := 0) (j := 2) (by norm_num) (Or.inr (by norm_num)),
    P.observed_eq (by norm_num) (Or.inl le_rfl)]

/-- Individuals `0` and `1` would name each other, and `2` would name `0`. -/
private def pairAndOther : Population (Fin 3) 1 :=
  ⟨![{1}, {0}, {0}], by decide, by decide⟩

/-- Individual `0` would name `1`, who would name `2`, who would name `0`. -/
private def threeCircle : Population (Fin 3) 1 :=
  ⟨![{1}, {2}, {0}], by decide, by decide⟩

/-- **Section 2** (`s2:zero-data`). In a sample without stages, `w₁₁₂` can be observed, and `w₁₁₁`
and `z₁₁` cannot: two populations can give the same data and differ in the number of mutual
relationships with one individual in the sample and in the number of sampled individuals who enter
none. -/
theorem no_stage_data :
    Population.DeterminedByData V 1 0 (fun P S => P.observed 1 2 0 S 2) ∧
    (∀ (P : Population V 1) (S : Set V), P.observed 1 2 0 S 2 = P.observed 1 2 1 S 2) ∧
    ∃ (N : ℕ) (P P' : Population (Fin N) 1) (S : Set (Fin N)),
      (∀ i ∈ P.interviewed S 0, P.names i = P'.names i) ∧
        P.observed 1 2 1 S 1 ≠ P'.observed 1 2 1 S 1 ∧
        P.sampledOutside 1 2 S ≠ P'.sampledOutside 1 2 S := by
  classical
  refine ⟨fun P P' S h => ?_, observed_no_stage, 3, pairAndOther, threeCircle, {0}, ?_, ?_, ?_⟩
  · exact Population.observed_congr h 2
  · rintro i (rfl : i = 0)
    rfl
  · have h1 : pairAndOther.relationships 1 2 = {{0, 1}} := by decide
    have h2 : threeCircle.relationships 1 2 = ∅ := by decide
    rw [Population.observed_eq le_rfl (Or.inl le_rfl),
      Population.observed_eq le_rfl (Or.inl le_rfl),
      h1, h2]
    have h3 : (((({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∩ {0}).ncard) = 1 := by
      rw [Set.ncard_eq_one]
      exact ⟨0, by ext i; simp⟩
    rw [Finset.filter_singleton, ite_eq_left h3]
    simp
  · have h1 : pairAndOther.relationships 1 2 = {{0, 1}} := by decide
    have h2 : threeCircle.relationships 1 2 = ∅ := by decide
    have h3 : {i ∈ ({0} : Set (Fin 3)) | ∀ A ∈ ({{0, 1}} : Finset (Finset (Fin 3))), i ∉ A} =
        ∅ := by
      ext i; simp; tauto
    have h4 : {i ∈ ({0} : Set (Fin 3)) | ∀ A ∈ (∅ : Finset (Finset (Fin 3))), i ∉ A} = {0} := by
      ext i; simp
    rw [Population.sampledOutside, Population.sampledOutside, h1, h2, h3, h4]
    simp

private lemma observedAtLeast_no_stage (S : Set V) :
    P.observedAtLeast 1 (1 + 1) 0 2 S = P.observed 1 2 0 S 2 := by simp [Population.observedAtLeast]

/-- **Section 2** (`s2:Mstar`). In a sample without stages with sampling fraction `f`, the number
`w₁₁₂` of mutual relationships observed has a binomial distribution with expected value `M₁₁ f ^ 2`,
and `M*₁₁ = w₁₁₂ / f ^ 2` is an unbiased estimator of `M₁₁` with variance `M₁₁ (1 - f ^ 2) / f ^ 2`.
-/
theorem no_stage_estimator {f : I} (hf : (0 : ℝ) < f) :
    (∃ r : I, (r : ℝ) = f ^ 2 ∧
      HasLaw (fun S => P.observed 1 2 0 S 2) Bin(P.numRelationships 1 2, r) setBer(Set.univ, f)) ∧
    ∫ S, (P.observed 1 2 0 S 2 : ℝ) ∂setBer(Set.univ, f) = (P.numRelationships 1 2 : ℝ) * f ^ 2 ∧
    ∫ S, (P.observed 1 2 0 S 2 : ℝ) / f ^ 2 ∂setBer(Set.univ, f) = (P.numRelationships 1 2 : ℝ) ∧
    Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] =
      P.numRelationships 1 2 * (1 - f ^ 2) / f ^ 2 := by
  have hlaw := P.hasLaw_observedAtLeast (s := 1) (g := 1 + 1) (t := 0) (d := 2) f (by norm_num)
    (Or.inr le_rfl)
  have h1 : (fun S => P.observed 1 2 0 S 2) = P.observedAtLeast 1 (1 + 1) 0 2 :=
    funext fun S => (observedAtLeast_no_stage P S).symm
  have hE := Population.integral_natCast f hlaw
  have h2 := P.integral_estimator (s := 1) (g := 1 + 1) (t := 0) (d := 2) f hf (by norm_num) le_rfl
    (Or.inr le_rfl)
  have h3 := P.variance_estimator (s := 1) (g := 1 + 1) (t := 0) (d := 2) f hf (by norm_num) le_rfl
    (Or.inr le_rfl)
  simp only [one_add_one_eq_two, tailProb_two_two] at hE h2 h3
  exact ⟨⟨_, tailProb_two_two f, h1 ▸ hlaw⟩, hE, h2, h3⟩

/-- **Section 2** (`s2:Mstar-mvu`). `M*₁₁` has minimum variance among the unbiased estimators of
`M₁₁` based on `w₁₁₂`, in a sample without stages, when the population characteristics are
completely unknown. -/
theorem no_stage_minimum_variance {f : I} (hf : (0 : ℝ) < f) {φ : ℕ → ℝ}
    (hφ : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, φ (Q.observed 1 2 0 S 2) ∂setBer(Set.univ, f) = Q.numRelationships 1 2) :
    Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] ≤
      Var[fun S => φ (P.observed 1 2 0 S 2); setBer(Set.univ, f)] := by
  have h := variance_estimator_le_of_counts (s := 1) (k := 1) (t := 0) (d := 2) P hf le_rfl le_rfl
    (by norm_num) le_rfl (Or.inr le_rfl) (f := fun w => φ (w ⟨2, by simp⟩)) hφ
  simp only [one_add_one_eq_two, tailProb_two_two] at h
  exact h

private lemma variance_Mhat_fraction {f : I} (hp0 : (0 : ℝ) < p)
    (hf : (f : ℝ) = 1 - (1 - (p : ℝ)) ^ 2) :
    Var[Mhat p P; setBer(Set.univ, p)] = P.numRelationships 1 2 * (1 - f) / f := by
  refine (variance_x₁₁ P hp0).trans ?_
  rw [hf]; ring_nf

/-- **Section 2** (`s2:compare`). Let the sample without stages have the sampling fraction
`f = 1 - (1 - p) ^ 2`, so that its expected size `N f` is the maximum expected number of individuals
interviewed in the one stage sample, and the expected number interviewed in the latter is no more.
The variance of `M̂₁₁` is `M₁₁ (1 - f) / f`; the difference of the variances of `M*₁₁` and `M̂₁₁` is
`M₁₁ (1 - f) / f ^ 2`, their relative difference is `1 / f`, and the ratio of the second to the
first is `f / (1 + f)`. -/
theorem compare_with_no_stage {f : I} (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (hf : (f : ℝ) = 1 - (1 - (p : ℝ)) ^ 2) :
    ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), f) = Fintype.card V * f ∧
    ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) ≤
      ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), f) ∧
    Var[Mhat p P; setBer(Set.univ, p)] = P.numRelationships 1 2 * (1 - f) / f ∧
    Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] -
        Var[Mhat p P; setBer(Set.univ, p)] = P.numRelationships 1 2 * (1 - f) / f ^ 2 ∧
    (1 ≤ P.numRelationships 1 2 →
      (Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] -
          Var[Mhat p P; setBer(Set.univ, p)]) / Var[Mhat p P; setBer(Set.univ, p)] = 1 / f ∧
      Var[Mhat p P; setBer(Set.univ, p)] /
          Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] = f / (1 + f)) := by
  have hf0 : (0 : ℝ) < f := by rw [hf]; nlinarith
  have hf1 : (0 : ℝ) < 1 - f := by
    rw [hf, sub_sub_cancel]; exact pow_pos (by linarith) 2
  have h1 := variance_Mhat_fraction P hp0 hf
  have h2 := (no_stage_estimator P hf0).2.2.2
  rw [h1, h2]
  refine ⟨(integral_sample_size P).2.1, ?_, rfl, ?_, fun hM => ?_⟩
  · rw [(integral_sample_size P).2.1, hf]
    exact one_stage_integral_interviewed_le P
  · field_simp; ring
  · have hM' : (0 : ℝ) < P.numRelationships 1 2 := by exact_mod_cast hM
    have hf2 : 1 - (f : ℝ) ^ 2 = (1 - f) * (1 + f) := by ring
    rw [hf2]
    refine ⟨?_, ?_⟩
    · field_simp; ring
    · field_simp

/-- **Sections 1 and 2** (`s1:twice`). The variance of the estimator in the sample without stages is
at least twice as large as in the one stage sample. The latter is preferable when `f < 1`. -/
theorem two_mul_variance_le {f : I} (hp0 : (0 : ℝ) < p) (hf : (f : ℝ) = 1 - (1 - (p : ℝ)) ^ 2) :
    2 * Var[Mhat p P; setBer(Set.univ, p)] ≤
      Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] ∧
    ((f : ℝ) < 1 → 1 ≤ P.numRelationships 1 2 →
      Var[Mhat p P; setBer(Set.univ, p)] <
        Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)]) := by
  have hf0 : (0 : ℝ) < f := by rw [hf]; nlinarith [p.2.2]
  have hf1 : (0 : ℝ) ≤ 1 - f := sub_nonneg.2 f.2.2
  -- For `p = 1` both variances are zero.
  rcases p.2.2.lt_or_eq with hp1 | hp1
  swap
  · have h1 : (f : ℝ) = 1 := by rw [hf, hp1]; norm_num
    refine ⟨?_, fun h => absurd h1 h.ne⟩
    rw [variance_Mhat_fraction P hp0 hf, h1]
    simp [variance_nonneg]
  obtain ⟨-, -, hv, hd, -⟩ := compare_with_no_stage P hp0 hp1 hf
  have hle : (P.numRelationships 1 2 : ℝ) * (1 - f) / f ≤
      P.numRelationships 1 2 * (1 - f) / f ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [f.2.2])
  refine ⟨by linarith, fun h1 hM => ?_⟩
  have hM' : (0 : ℝ) < P.numRelationships 1 2 := by exact_mod_cast hM
  have h2 : (0 : ℝ) < 1 - f := by linarith
  have h3 : 0 < (P.numRelationships 1 2 : ℝ) * (1 - f) / f ^ 2 := by positivity
  linarith

end Goodman1961
