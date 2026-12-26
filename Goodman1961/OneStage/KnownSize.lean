module

public import Goodman1961.OneStage.MinimumVariance

/-!
# Section 2: estimation when the population size is known

When `N = 2 M₁₁ + T₁₁` is known, `x₁₁` is not a sufficient statistic, but `(x₁₁, z₁₁)` is, and
`M̃₁₁ = (N - z₁₁ / p) / 2` is another unbiased estimator of `M₁₁`. It is compared with `M̂₁₁` and
averaged with it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

/-- The estimator `M̂₁₁ = x₁₁ / (p (2 - p))`. -/
noncomputable def Mhat (p : I) (P : Population V 1) (S : Set V) : ℝ :=
  (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p))

/-- The estimator `M̃₁₁ = (N - z₁₁ / p) / 2`, when the population size `N` is known. -/
noncomputable def Mtilde (p : I) (P : Population V 1) (S : Set V) : ℝ :=
  ((Fintype.card V : ℝ) - P.sampledOutside 1 2 S / p) / 2

/-- A population of `N` individuals with a given number of mutual relationships. -/
private lemma exists_population_of_size {N M T : ℕ} (hN : 2 * M + T = N)
    (h : 1 ≤ M ∨ ¬ Population.Exceptional 1 1 T) :
    ∃ Q : Population (Fin N) 1, Q.numRelationships 1 2 = M ∧ Q.numOutside 1 2 = T := by
  obtain ⟨N', Q, hM, hT⟩ := Population.exists_population (s := 1) (k := 1) le_rfl le_rfl M T h
  have h := (card_members Q).2
  rw [show Q.numRelationships 1 2 = M from hM, show Q.numOutside 1 2 = T from hT,
    Fintype.card_fin] at h
  obtain rfl : N' = N := by omega
  exact ⟨Q, hM, hT⟩

private lemma measureReal_z (c : ℕ) : setBer(Set.univ, p).real {S | P.sampledOutside 1 2 S = c} =
    (P.numOutside 1 2).choose c * (p : ℝ) ^ c * (1 - p) ^ (P.numOutside 1 2 - c) :=
  ((P.hasLaw_sampledOutside p).measureReal_eq (p := fun z => z = c) .of_discrete).trans
    (binomial_real_singleton _ _ _)

/-- **Section 2** (`s2:N-known`). When `N` is known, `x₁₁` is not a sufficient statistic for
`(w₁₁₁, w₁₁₂, z₁₁)`, for each population size `N ≥ 3`: the conditional distribution given `x₁₁` is
not the same for all the populations of size `N`. (For `N = 2` there is one population.) -/
theorem not_sufficient_x₁₁ (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {N : ℕ} (hN : 3 ≤ N) :
    ¬ ∃ κ : ℕ → ℕ → ℕ → ℕ → ℝ, ∀ (Q : Population (Fin N) 1) (x a b c : ℕ),
      setBer(Set.univ, p).real {S | Q.observedAtLeast 1 2 1 1 S = x ∧ Q.observed 1 2 1 S 1 = a ∧
          Q.observed 1 2 1 S 2 = b ∧ Q.sampledOutside 1 2 S = c} =
        setBer(Set.univ, p).real {S | Q.observedAtLeast 1 2 1 1 S = x} * κ x a b c := by
  rintro ⟨κ, hκ⟩
  have hset (Q : Population (Fin N) 1) : {S : Set (Fin N) | Q.observedAtLeast 1 2 1 1 S = 0 ∧
      Q.observed 1 2 1 S 1 = 0 ∧ Q.observed 1 2 1 S 2 = 0 ∧ Q.sampledOutside 1 2 S = N} =
      {S | Q.observedAtLeast 1 2 1 1 S = 0 ∧ Q.sampledOutside 1 2 S = N} := by
    ext S
    have := (counts Q S).2.2.2
    simp only [Set.mem_ofPred_eq]
    omega
  have key (Q : Population (Fin N) 1) := hκ Q 0 0 0 N
  simp_rw [hset, (equation1 _).1, distribution_x₁₁, measureReal_z] at key
  obtain ⟨Q₀, hM₀, hT₀⟩ := exists_population_of_size (N := N) (M := 0) (T := N) (by omega)
    (Or.inr (by unfold Population.Exceptional; omega))
  obtain ⟨Q₁, hM₁, hT₁⟩ := exists_population_of_size (N := N) (M := 1) (T := N - 2) (by omega)
    (Or.inl le_rfl)
  have h0 := key Q₀
  have h1 := key Q₁
  rw [hM₀, hT₀] at h0
  rw [hM₁, hT₁, Nat.choose_eq_zero_of_lt (by omega : N - 2 < N)] at h1
  have hq : (1 - (p : ℝ)) ≠ 0 := by linarith
  simp [hq] at h0 h1
  rw [h1] at h0
  exact (pow_pos hp0 N).ne' h0

/-- **Section 2** (`s2:N-known-sufficient`). When `N` is known, `(x₁₁, z₁₁)` is a sufficient
statistic for the simplified set of data. -/
theorem sufficient_x₁₁_z₁₁ (hp : (0 : ℝ) < p) :
    ∃ κ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ, ∀ (N : ℕ) (Q : Population (Fin N) 1) (x z a b c : ℕ),
      setBer(Set.univ, p).real {S | (Q.observedAtLeast 1 2 1 1 S = x ∧ Q.sampledOutside 1 2 S = z) ∧
          Q.observed 1 2 1 S 1 = a ∧ Q.observed 1 2 1 S 2 = b ∧ Q.sampledOutside 1 2 S = c} =
        setBer(Set.univ, p).real
          {S | Q.observedAtLeast 1 2 1 1 S = x ∧ Q.sampledOutside 1 2 S = z} * κ x z a b c := by
  classical
  refine ⟨fun x z a b c => if a + b = x ∧ c = z then
    ((p : ℝ) / (2 - p)) ^ b * (1 - (p : ℝ) / (2 - p)) ^ a * (a + b).choose a else 0,
    fun N Q x z a b c => ?_⟩
  by_cases h : a + b = x ∧ c = z
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, reduceIte]
    set A := {S : Set (Fin N) | Q.observedAtLeast 1 2 1 1 S = a + b ∧ Q.sampledOutside 1 2 S = c}
        with hA
    set B := {S : Set (Fin N) | Q.observed 1 2 1 S 1 = a ∧ Q.observed 1 2 1 S 2 = b ∧
      Q.sampledOutside 1 2 S = c} with hB
    change setBer(Set.univ, p).real (A ∩ B) = _
    by_cases h0 : setBer(Set.univ, p) A = 0
    · rw [measureReal_def, measureReal_def, h0, measure_mono_null Set.inter_subset_left h0]
      simp
    · have h1 := conditional_distribution Q hp a b c h0
      rw [← hA, ← hB, measureReal_def, cond_apply .of_discrete, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def] at h1
      rw [← h1, mul_inv_cancel_left₀]
      exact fun h2 => h0 ((measureReal_eq_zero_iff).1 h2)
  · beta_reduce
    rw [ite_eq_right h, mul_zero]
    refine (congrArg _ (Set.eq_empty_iff_forall_notMem.2 fun S hS => ?_)).trans measureReal_empty
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hS
    have := (counts Q S).2.2.2
    omega

/-- **Section 2** (`s2:z`). The variable `z₁₁` has a binomial distribution with expected value
`T₁₁ p`; `T̂₁₁ = z₁₁ / p` is an unbiased estimator of `T₁₁`, and `M̃₁₁ = (N - z₁₁ / p) / 2` is an
unbiased estimator of `M₁₁`, with variance `T₁₁ q / (4 p)`. -/
theorem hasLaw_z₁₁ (hp : (0 : ℝ) < p) :
    HasLaw (P.sampledOutside 1 2) Bin(P.numOutside 1 2, p) setBer(Set.univ, p) ∧
    ∫ S, (P.sampledOutside 1 2 S : ℝ) ∂setBer(Set.univ, p) = (P.numOutside 1 2 : ℝ) * p ∧
    ∫ S, (P.sampledOutside 1 2 S : ℝ) / p ∂setBer(Set.univ, p) = (P.numOutside 1 2 : ℝ) ∧
    ∫ S, Mtilde p P S ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ) ∧
    Var[Mtilde p P; setBer(Set.univ, p)] = P.numOutside 1 2 * (1 - p) / (4 * p) := by
  have hz := P.hasLaw_sampledOutside (s := 1) (g := 2) p
  have hE := Population.integral_natCast p hz
  have hEz : ∫ S, (P.sampledOutside 1 2 S : ℝ) / p ∂setBer(Set.univ, p) = P.numOutside 1 2 := by
    rw [integral_div, hE, mul_div_cancel_right₀ _ hp.ne']
  have hN : (Fintype.card V : ℝ) = 2 * P.numRelationships 1 2 + P.numOutside 1 2 := by
    exact_mod_cast (card_members P).2.symm
  refine ⟨hz, hE, hEz, ?_, ?_⟩
  · simp only [Mtilde]
    rw [integral_div, integral_sub (integrable_const _) (integrable_of_finite' _), hEz,
      integral_const,
      probReal_univ, one_smul, hN]
    ring
  · have h1 : Mtilde p P = fun S =>
        (Fintype.card V : ℝ) / 2 - 1 / (2 * p) * (P.sampledOutside 1 2 S : ℝ) := by
      ext S; simp only [Mtilde]; field_simp
    rw [h1, variance_const_sub Measurable.of_discrete.aestronglyMeasurable, variance_const_mul,
      Population.variance_natCast p hz]
    field_simp
    ring

private lemma variance_Mhat' (hp : (0 : ℝ) < p) : Var[Mhat p P; setBer(Set.univ, p)] =
    P.numRelationships 1 2 * (1 - p) ^ 2 / (p * (2 - p)) := variance_x₁₁ P hp

private lemma integral_Mhat' (hp : (0 : ℝ) < p) : ∫ S, Mhat p P S ∂setBer(Set.univ, p) =
    (P.numRelationships 1 2 : ℝ) := (hasLaw_x₁₁ P).2.2.2 hp

/-- **Section 2** (`s2:E`). The ratio of the variances of `M̂₁₁` and `M̃₁₁` is
`E = 2 M₁₁ (1 - p) / (T₁₁ (1 - p / 2))`. It is better to use `M̂₁₁` when `2 M₁₁ / T₁₁` is small and
`M̃₁₁` when it is large: the threshold is `(1 - p / 2) / (1 - p)`. -/
theorem variance_ratio (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hT : 1 ≤ P.numOutside 1 2) :
    Var[Mhat p P; setBer(Set.univ, p)] / Var[Mtilde p P; setBer(Set.univ, p)] =
      2 * P.numRelationships 1 2 * (1 - p) / (P.numOutside 1 2 * (1 - p / 2)) ∧
    (2 * (P.numRelationships 1 2 : ℝ) / P.numOutside 1 2 < (1 - p / 2) / (1 - p) →
      Var[Mhat p P; setBer(Set.univ, p)] < Var[Mtilde p P; setBer(Set.univ, p)]) ∧
    ((1 - (p : ℝ) / 2) / (1 - p) < 2 * (P.numRelationships 1 2 : ℝ) / P.numOutside 1 2 →
      Var[Mtilde p P; setBer(Set.univ, p)] < Var[Mhat p P; setBer(Set.univ, p)]) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have h2 : (0 : ℝ) < 2 - p := by linarith
  have h3 : (0 : ℝ) < 1 - p / 2 := by linarith
  have hT' : (0 : ℝ) < P.numOutside 1 2 := by exact_mod_cast hT
  rw [variance_Mhat' P hp0, (hasLaw_z₁₁ P hp0).2.2.2.2]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · field_simp
    ring
  · rw [div_lt_div_iff₀ hT' hq] at h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 2 * p * (1 - p) by positivity)
    linarith
  · rw [div_lt_div_iff₀ hq hT'] at h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 2 * p * (1 - p) by positivity)
    linarith

/-- **Section 2** (`s2:average`). Any weighted average `G M̂₁₁ + (1 - G) M̃₁₁` is unbiased, and
`M̂₁₁` and `M̃₁₁` are statistically independent. -/
theorem weighted_average (hp : (0 : ℝ) < p) :
    (∀ G : ℝ, ∫ S, (G * Mhat p P S + (1 - G) * Mtilde p P S) ∂setBer(Set.univ, p) =
      (P.numRelationships 1 2 : ℝ)) ∧
    IndepFun (Mhat p P) (Mtilde p P) setBer(Set.univ, p) := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [integral_add (integrable_of_finite' _) (integrable_of_finite' _), integral_const_mul,
      integral_const_mul, integral_Mhat' P hp, (hasLaw_z₁₁ P hp).2.2.2.1]
    ring
  · exact (equation1 P).2.comp (Measurable.of_discrete (f := fun x : ℕ => (x : ℝ) / (p * (2 - p))))
      (Measurable.of_discrete (f := fun z : ℕ => ((Fintype.card V : ℝ) - z / p) / 2))

/-- **Section 2** (`s2:G`). The value of `G` that minimizes the variance of the weighted average is
`G = 1 / (1 + E)`, where `E` is the ratio of the variances of `M̂₁₁` and `M̃₁₁`. -/
theorem weighted_average_min (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hT : 1 ≤ P.numOutside 1 2)
    {E : ℝ} (hE : E = Var[Mhat p P; setBer(Set.univ, p)] / Var[Mtilde p P; setBer(Set.univ, p)])
    {G : ℝ} (hG : G ≠ 1 / (1 + E)) :
    Var[fun S => 1 / (1 + E) * Mhat p P S + (1 - 1 / (1 + E)) * Mtilde p P S; setBer(Set.univ, p)] <
      Var[fun S => G * Mhat p P S + (1 - G) * Mtilde p P S; setBer(Set.univ, p)] := by
  have hV (G : ℝ) : Var[fun S => G * Mhat p P S + (1 - G) * Mtilde p P S; setBer(Set.univ, p)] =
      G ^ 2 * Var[Mhat p P; setBer(Set.univ, p)] +
        (1 - G) ^ 2 * Var[Mtilde p P; setBer(Set.univ, p)] := by
    rw [variance_fun_add (memLp_two_of_finite _) (memLp_two_of_finite _), variance_const_mul,
      variance_const_mul, covariance_const_mul_left, covariance_const_mul_right,
      (weighted_average P hp0).2.covariance_eq_zero (memLp_two_of_finite _) (memLp_two_of_finite _)]
    ring
  rw [hV, hV]
  have hb : 0 < Var[Mtilde p P; setBer(Set.univ, p)] := by
    have hq : (0 : ℝ) < 1 - p := by linarith
    have hT' : (0 : ℝ) < P.numOutside 1 2 := by exact_mod_cast hT
    rw [(hasLaw_z₁₁ P hp0).2.2.2.2]; positivity
  have ha : 0 ≤ Var[Mhat p P; setBer(Set.univ, p)] := variance_nonneg _ _
  set a := Var[Mhat p P; setBer(Set.univ, p)]
  set b := Var[Mtilde p P; setBer(Set.univ, p)]
  have hG' : 1 / (1 + E) = b / (a + b) := by rw [hE]; field_simp; ring
  have h0 : G - b / (a + b) ≠ 0 := by rw [← hG']; exact sub_ne_zero.2 hG
  have h1 : 0 < (a + b) * (G - b / (a + b)) ^ 2 := by positivity
  rw [hG', ← sub_pos]
  convert h1 using 1
  field_simp
  ring

/-- **Section 2** (`s2:varhat`). Unbiased estimators of the variances of `M̂₁₁` and `M̃₁₁`:
`M̂₁₁ q ^ 2 / (p (2 - p))` and `T̂₁₁ q / (4 p)`. When `N` is known there are others, among them
`M̃₁₁ q ^ 2 / (p (2 - p))` and `(N - 2 M̂₁₁) q / (4 p)`. -/
theorem integral_varhat_Mhat_Mtilde (hp : (0 : ℝ) < p) :
    ∫ S, Mhat p P S * (1 - p) ^ 2 / (p * (2 - p)) ∂setBer(Set.univ, p) =
      Var[Mhat p P; setBer(Set.univ, p)] ∧
    ∫ S, (P.sampledOutside 1 2 S : ℝ) / p * (1 - p) / (4 * p) ∂setBer(Set.univ, p) =
      Var[Mtilde p P; setBer(Set.univ, p)] ∧
    ∫ S, Mtilde p P S * (1 - p) ^ 2 / (p * (2 - p)) ∂setBer(Set.univ, p) =
      Var[Mhat p P; setBer(Set.univ, p)] ∧
    ∫ S, ((Fintype.card V : ℝ) - 2 * Mhat p P S) * (1 - p) / (4 * p) ∂setBer(Set.univ, p) =
      Var[Mtilde p P; setBer(Set.univ, p)] := by
  have h2 : (0 : ℝ) < 2 - p := by have := p.2.2; linarith
  have hN : (2 * P.numRelationships 1 2 + P.numOutside 1 2 : ℝ) = Fintype.card V := by
    exact_mod_cast (card_members P).2
  obtain ⟨-, -, hz, hMt, hVt⟩ := hasLaw_z₁₁ P hp
  rw [variance_Mhat' P hp, hVt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_div, integral_mul_const, integral_Mhat' P hp]
  · rw [integral_div, integral_mul_const, hz]
  · rw [integral_div, integral_mul_const, hMt]
  · rw [integral_div, integral_mul_const,
      integral_sub (integrable_const _) (integrable_of_finite' _),
      integral_const_mul, integral_Mhat' P hp, ← hN]
    simp

/-- The estimate of `G = 1 / (1 + E) = σ²(M̃₁₁) / (σ²(M̃₁₁) + σ²(M̂₁₁))` from the data, with the
unbiased estimators of the two variances. When both are zero, the estimate is an arbitrary value
`G₀`. -/
noncomputable def Ghat (p : I) (G₀ : ℝ) (P : Population V 1) (S : Set V) : ℝ :=
  if P.observedAtLeast 1 2 1 1 S = 0 ∧ P.sampledOutside 1 2 S = 0 then G₀ else
    ((P.sampledOutside 1 2 S : ℝ) / p * (1 - p) / (4 * p)) /
      ((P.sampledOutside 1 2 S : ℝ) / p * (1 - p) / (4 * p) +
        Mhat p P S * (1 - p) ^ 2 / (p * (2 - p)))

private lemma integral_x₁₁_z₁₁ (h : ℕ → ℕ → ℝ) :
    ∫ S, h (P.observedAtLeast 1 2 1 1 S) (P.sampledOutside 1 2 S) ∂setBer(Set.univ, p) =
      ∫ z, ∫ x, h x z ∂Bin(P.numRelationships 1 2, ⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩)
        ∂Bin(P.numOutside 1 2, p) := by
  rw [← integral_total_snd, ← P.integral_simplified (s := 1) (g := 2) (t := 1) (d := 1) le_rfl
    (Or.inl le_rfl) fun y => h (total y) y.2]
  simp_rw [Population.total_simplified]
  rfl

/-- **Section 2** (`s2:plugin`). If `E` and then `G` are estimated from the data used to compute
`M̂₁₁` and `M̃₁₁`, the weighted average is in general not unbiased: for `p = 1 / 2` and populations
of three individuals it is biased at some population, whatever value is given to the estimate of `G`
when the estimates of both variances are zero. -/
theorem weighted_average_estimated_biased (hp : (p : ℝ) = 1 / 2) (G₀ : ℝ) :
    ∃ Q : Population (Fin 3) 1,
      ∫ S, (Ghat p G₀ Q S * Mhat p Q S + (1 - Ghat p G₀ Q S) * Mtilde p Q S) ∂setBer(Set.univ, p) ≠
        (Q.numRelationships 1 2 : ℝ) := by
  let G : ℕ → ℕ → ℝ := fun x z => if x = 0 ∧ z = 0 then G₀ else
    ((z : ℝ) / p * (1 - p) / (4 * p)) / ((z : ℝ) / p * (1 - p) / (4 * p) +
      (x : ℝ) / (p * (2 - p)) * (1 - p) ^ 2 / (p * (2 - p)))
  let h : ℕ → ℕ → ℝ := fun x z =>
    G x z * ((x : ℝ) / (p * (2 - p))) + (1 - G x z) * ((((3 : ℕ) : ℝ) - z / p) / 2)
  have hint (Q : Population (Fin 3) 1) :
      ∫ S, (Ghat p G₀ Q S * Mhat p Q S + (1 - Ghat p G₀ Q S) * Mtilde p Q S) ∂setBer(Set.univ, p) =
        ∫ z, ∫ x, h x z ∂Bin(Q.numRelationships 1 2, ⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩)
          ∂Bin(Q.numOutside 1 2, p) := by
    rw [← integral_x₁₁_z₁₁]
    simp only [Ghat, Mhat, Mtilde, Fintype.card_fin]
    rfl
  have ht : tailProb 2 1 p = 3 / 4 := by rw [tailProb_one, hp]; norm_num
  have h1 : Finset.Iic 1 = {0, 1} := rfl
  have h0 : Finset.Iic 0 = {0} := rfl
  have h3 : Finset.Iic 3 = {0, 1, 2, 3} := rfl
  by_cases hG : G₀ = 1
  · obtain ⟨Q, hM, hT⟩ := exists_population_of_size (N := 3) (M := 1) (T := 1) (by norm_num)
      (Or.inl le_rfl)
    refine ⟨Q, ?_⟩
    rw [hint, hM, hT]
    simp only [integral_binomial, h1, h, G, ht, hp, hG]
    norm_num
  · obtain ⟨Q, hM, hT⟩ := exists_population_of_size (N := 3) (M := 0) (T := 3) (by norm_num)
      (Or.inr (by unfold Population.Exceptional; omega))
    refine ⟨Q, ?_⟩
    rw [hint, hM, hT]
    simp only [integral_binomial, h0, h3, h, G, ht, hp]
    norm_num
    intro hcon
    exact hG (by linarith)

/-- The logarithm of the likelihood of `M` given `x₁₁ = x` and `z₁₁ = z`, when `N` is known and the
two binomial distributions are replaced by the normal distributions with the same mean and variance.
-/
noncomputable def approxLogLikelihood (p N x z M : ℝ) : ℝ :=
  -Real.log (2 * Real.pi * (M * (1 - (1 - p) ^ 2) * (1 - p) ^ 2)) / 2 -
      (x - M * (1 - (1 - p) ^ 2)) ^ 2 / (2 * (M * (1 - (1 - p) ^ 2) * (1 - p) ^ 2)) -
    Real.log (2 * Real.pi * ((N - 2 * M) * p * (1 - p))) / 2 -
      (z - (N - 2 * M) * p) ^ 2 / (2 * ((N - 2 * M) * p * (1 - p)))

/-- **Section 2** (`s2:quartic`). The paper says that when `N` is large and `M₁₁ / N` is a fixed
constant, an approximation to the maximum likelihood estimator of `M₁₁` is found by solving an
equation of the fourth degree, and names neither the approximation nor the equation. Here the two
binomial distributions are approximated by normal ones. The maximum likelihood estimator of `M₁₁`
for the normal distributions is then found among the roots of an equation of the fourth degree in
`M`, with coefficients that are functions of `x₁₁`, `z₁₁`, `p` and `N`: the critical points of the
logarithm of the likelihood in `0 < M < N / 2` are the roots of this equation. -/
theorem exists_quartic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : Fin 5 → ℝ → ℝ → ℝ → ℝ, (∀ N x z, c 4 N x z ≠ 0) ∧
      ∀ N x z M : ℝ, 0 < M → 2 * M < N →
        (deriv (approxLogLikelihood p N x z) M = 0 ↔ ∑ i : Fin 5, c i N x z * M ^ (i : ℕ) = 0) := by
  set a := 1 - (1 - p) ^ 2 with ha
  set A := a * (1 - p) ^ 2 with hA
  set B := p * (1 - p) with hB
  set K := 2 * A * p ^ 2 - a ^ 2 * B with hK
  have hq : 0 < 1 - p := by linarith
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hK0 : K = -(a * p ^ 3 * (1 - p)) := by rw [hK, hA, hB, ha]; ring
  refine ⟨![fun N x _ => B * x ^ 2 * N ^ 2, fun N x _ => -(A * B * N ^ 2) - 4 * B * x ^ 2 * N,
    fun N x z => 6 * A * B * N + 4 * B * x ^ 2 + K * N ^ 2 - 2 * A * z ^ 2,
    fun N _ _ => -(8 * A * B) - 4 * K * N, fun _ _ _ => 4 * K], fun N x z => ?_,
    fun N x z M hM hN => ?_⟩
  · change 4 * K ≠ 0
    rw [hK0]
    have : 0 < a * p ^ 3 * (1 - p) := by positivity
    linarith
  have hT : 0 < N - 2 * M := by linarith
  have hd : HasDerivAt (approxLogLikelihood p N x z)
      (-1 / (2 * M) + x ^ 2 / (2 * A * M ^ 2) - a ^ 2 / (2 * A) + 1 / (N - 2 * M) -
        z ^ 2 / (B * (N - 2 * M) ^ 2) + p ^ 2 / B) M := by
    have e1 : HasDerivAt (fun M : ℝ => 2 * Real.pi * (M * a * (1 - p) ^ 2))
        (2 * Real.pi * (1 * a * (1 - p) ^ 2)) M :=
      (((hasDerivAt_id M).mul_const a).mul_const ((1 - p) ^ 2)).const_mul (2 * Real.pi)
    have e2 : HasDerivAt (fun M : ℝ => x - M * a) (-(1 * a)) M :=
      ((hasDerivAt_id M).mul_const a).const_sub x
    have e3 : HasDerivAt (fun M : ℝ => 2 * (M * a * (1 - p) ^ 2)) (2 * (1 * a * (1 - p) ^ 2)) M :=
      (((hasDerivAt_id M).mul_const a).mul_const ((1 - p) ^ 2)).const_mul 2
    have e4 : HasDerivAt (fun M : ℝ => N - 2 * M) (-(2 * 1)) M :=
      ((hasDerivAt_id M).const_mul 2).const_sub N
    have e5 : HasDerivAt (fun M : ℝ => 2 * Real.pi * ((N - 2 * M) * p * (1 - p)))
        (2 * Real.pi * (-(2 * 1) * p * (1 - p))) M :=
      ((e4.mul_const p).mul_const (1 - p)).const_mul (2 * Real.pi)
    have e6 : HasDerivAt (fun M : ℝ => z - (N - 2 * M) * p) (-(-(2 * 1) * p)) M :=
      (e4.mul_const p).const_sub z
    have e7 : HasDerivAt (fun M : ℝ => 2 * ((N - 2 * M) * p * (1 - p)))
        (2 * (-(2 * 1) * p * (1 - p))) M :=
      ((e4.mul_const p).mul_const (1 - p)).const_mul 2
    have hpi := Real.pi_pos
    have h := ((((e1.log (by positivity)).neg.div_const 2).sub
      ((e2.pow 2).div e3 (by positivity))).sub ((e5.log (by positivity)).div_const 2)).sub
      ((e6.pow 2).div e7 (by positivity))
    refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (.of_forall fun M => ?_)) ?_
    · simp only [approxLogLikelihood, ← ha]; rfl
    · rw [hA, hB]
      simp only [Pi.pow_apply]
      field_simp
      ring
  rw [hd.deriv]
  have hmul : (∑ i : Fin 5, (![fun N x _ => B * x ^ 2 * N ^ 2,
      fun N x _ => -(A * B * N ^ 2) - 4 * B * x ^ 2 * N,
      fun N x z => 6 * A * B * N + 4 * B * x ^ 2 + K * N ^ 2 - 2 * A * z ^ 2,
      fun N _ _ => -(8 * A * B) - 4 * K * N, fun _ _ _ => 4 * K] : Fin 5 → ℝ → ℝ → ℝ → ℝ) i N x z *
        M ^ (i : ℕ)) =
      (-1 / (2 * M) + x ^ 2 / (2 * A * M ^ 2) - a ^ 2 / (2 * A) + 1 / (N - 2 * M) -
        z ^ 2 / (B * (N - 2 * M) ^ 2) + p ^ 2 / B) * (2 * A * B * M ^ 2 * (N - 2 * M) ^ 2) := by
    simp only [Fin.sum_univ_five]
    change B * x ^ 2 * N ^ 2 * M ^ 0 + (-(A * B * N ^ 2) - 4 * B * x ^ 2 * N) * M ^ 1 +
      (6 * A * B * N + 4 * B * x ^ 2 + K * N ^ 2 - 2 * A * z ^ 2) * M ^ 2 +
      (-(8 * A * B) - 4 * K * N) * M ^ 3 + 4 * K * M ^ 4 = _
    rw [hK]
    clear_value A B a
    generalize hT' : N - 2 * M = T at hT ⊢
    obtain rfl : N = T + 2 * M := by linarith
    field_simp
    ring
  rw [hmul]
  constructor
  · intro h; rw [h, zero_mul]
  · intro h
    exact (mul_eq_zero.1 h).resolve_right (by positivity)

end Goodman1961
