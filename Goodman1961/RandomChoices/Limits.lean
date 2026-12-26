module

public import Goodman1961.RandomChoices.Influence
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Section 5: large populations with random choices

As `N → ∞`, the expected proportions `Pr_k{i₁, …, i_s}` approach products of Poisson probabilities, the
proportions converge in probability to these limits, and the proportion of the population interviewed
converges in probability to `I_s`, where `I_0 = p` and `I_s = 1 - (1 - p) exp (-k I_{s-1})`.

Convergence in probability is for random variables on different spaces, one for each `N`: the
probability of a deviation of `ε` or more tends to zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {k s : ℕ} {p : I}

/-- **Section 5** (`s5:prop1-limit`). The expected proportion of the population interviewed when a one stage
`k` name sample is drawn approaches `1 - (1 - p) e ^ (-p k)` as `N → ∞`. -/
theorem tendsto_integral_proportion_one_stage (k : ℕ) (p : I) :
    Tendsto (fun N : ℕ => ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / N ∂setBer(Set.univ, p)
      ∂randomChoices (Fin N) k) atTop (𝓝 (1 - (1 - p) * Real.exp (-(p * k)))) := by
  have h1 := (Real.tendsto_one_add_div_pow_exp (-(p * k))).comp (tendsto_sub_atTop_nat 1)
  refine (tendsto_const_nhds.sub (h1.const_mul (1 - (p : ℝ)))).congr' ?_
  filter_upwards [eventually_ge_atTop (k + 2)] with N hN
  have h := (integral_proportion_one_stage (V := Fin N) (k := k) (p := p)
    (by simp; omega) (by simp; omega)).2.2.1
  rw [Fintype.card_fin] at h
  rw [h, Function.comp_apply, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, neg_div,
    ← sub_eq_add_neg]

/-- The limit `Pr_k^∞{i₁, …, i_s} = e ^ (-k (1 + i*)) k ^ i₁ (k i₁) ^ i₂ ⋯ (k i_{s-1}) ^ i_s / (i₁! ⋯ i_s!)`, with
`i* = i₁ + ⋯ + i_{s-1}`, as a product of Poisson probabilities: `i₁` has mean `k`, and `i_{t+1}` has mean
`k i_t`. -/
noncomputable def PrkLimit (k : ℕ) : (s : ℕ) → (Fin s → ℕ) → ℝ
  | 0, _ => 1
  | 1, m => (k : ℝ) ^ m 0 * Real.exp (-k) / (m 0)!
  | s + 2, m => PrkLimit k (s + 1) (fun t => m t.castSucc) *
      (((k : ℝ) * m (Fin.last s).castSucc) ^ m (Fin.last (s + 1)) *
        Real.exp (-(k * m (Fin.last s).castSucc)) / (m (Fin.last (s + 1)))!)

/-- **Section 5** (`s5:Pr-limit-form`). The paper's closed form of the limit, for `s ≥ 1`: here `m 0 = i₁`,
and the product runs over the pairs of consecutive steps. -/
theorem PrkLimit_eq (k s : ℕ) (m : Fin (s + 1) → ℕ) :
    PrkLimit k (s + 1) m =
      Real.exp (-(k * (1 + ∑ t : Fin s, (m t.castSucc : ℝ)))) * (k : ℝ) ^ m 0 *
        (∏ t : Fin s, ((k : ℝ) * m t.castSucc) ^ m t.succ) / ∏ t, ((m t)! : ℝ) := by
  induction s with
  | zero => simp [PrkLimit, mul_comm]
  | succ s ih =>
    rw [PrkLimit, ih]
    rw [Fin.sum_univ_castSucc (n := s), Fin.prod_univ_castSucc (n := s) (f := fun t => _ ^ _),
      Fin.prod_univ_castSucc (n := s + 1)]
    have he : Real.exp (-(k * (1 + (∑ t : Fin s, (m t.castSucc.castSucc : ℝ) +
        m (Fin.last s).castSucc)))) =
          Real.exp (-(k * (1 + ∑ t : Fin s, (m t.castSucc.castSucc : ℝ)))) *
            Real.exp (-(k * m (Fin.last s).castSucc)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
    field_simp

/-- For a fixed `i`, `M (1 - C(M - i, k) / C(M, k))` approaches `k i` as `M → ∞`. -/
private lemma tendsto_mul_one_sub_choose_ratio (i k : ℕ) :
    Tendsto (fun M : ℕ => (M : ℝ) * (1 - ((M - i).choose k : ℝ) / M.choose k)) atTop
      (𝓝 (k * i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hR : Tendsto (fun M : ℕ => ((M - i).choose k : ℝ) / M.choose k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_zero_of_tendsto_mul_atTop ih)
    have hq : Tendsto (fun M : ℕ => (M : ℝ) / (M - k)) atTop (𝓝 1) := by
      have h : Tendsto (fun M : ℕ => 1 - (k : ℝ) / M) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
      have h' := h.inv₀ (by simp)
      rw [sub_zero, inv_one] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with M hM
      have h1 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have h2 : (M : ℝ) - k ≠ 0 := by
        have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hM
        linarith
      field_simp
    have h := ih.add ((hR.mul hq).mul_const (i : ℝ))
    rw [show ((k + 1 : ℕ) : ℝ) * i = k * i + 1 * 1 * i by push_cast; ring]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (k + i + 1)] with M hM
    have h1 : (M.choose (k + 1) : ℝ) * (k + 1) = M.choose k * (M - k) := by
      have := Nat.choose_succ_right_eq M k
      rw [← Nat.cast_sub (by omega : k ≤ M)]; exact_mod_cast this
    have h2 : ((M - i).choose (k + 1) : ℝ) * (k + 1) = (M - i).choose k * (M - i - k) := by
      have := Nat.choose_succ_right_eq (M - i) k
      rw [← Nat.cast_sub (by omega : i ≤ M), ← Nat.cast_sub (by omega : k ≤ M - i)]
      exact_mod_cast this
    have hM' : (k : ℝ) + i + 1 ≤ M := by exact_mod_cast hM
    have h3 : (M : ℝ) - k ≠ 0 := by
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith
    have h4 : (M.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h5 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h6 : (M.choose (k + 1) : ℝ) = M.choose k * (M - k) / (k + 1) := by
      rw [← h1]; field_simp
    have h7 : ((M - i).choose (k + 1) : ℝ) = (M - i).choose k * (M - i - k) / (k + 1) := by
      rw [← h2]; field_simp
    rw [h6, h7]
    field_simp
    ring

/-- The limit of the factor of `i_{t+1}` in `Prk`: a Poisson probability with mean `k i_t`. -/
private lemma tendsto_factor (k a i m : ℕ) :
    Tendsto (fun N : ℕ => ((N - 1 - (a + i)).choose m : ℝ) *
        (1 - avoidProb N k a (a + i)) ^ m * avoidProb N k a (a + i) ^ (N - 1 - (a + i + m)))
      atTop (𝓝 (((k : ℝ) * i) ^ m * Real.exp (-(k * i)) / m !)) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - avoidProb (n + 1 + (a + i)) k a (a + i))) atTop
      (𝓝 (k * i)) := by
    have hM : Tendsto (fun n : ℕ => n - 1 + i) atTop atTop :=
      (tendsto_add_atTop_nat i).comp (tendsto_sub_atTop_nat 1)
    have h1 := (tendsto_mul_one_sub_choose_ratio i k).comp hM
    have h2 := ((tendsto_zero_of_tendsto_mul_atTop
      (tendsto_mul_one_sub_choose_ratio i k)).comp hM).const_mul (1 - (i : ℝ))
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, avoidProb]
    rw [show n + 1 + (a + i) - 2 - (a + i) = n - 1 + i - i by omega,
      show n + 1 + (a + i) - 2 - a = n - 1 + i by omega]
    push_cast [Nat.cast_sub hn]
    ring
  have h1 := (tendsto_choose_mul_pow_of_tendsto_mul_atTop m h0).comp
    ((tendsto_sub_atTop_nat (a + i)).comp (tendsto_sub_atTop_nat 1))
  rw [mul_comm (Real.exp _)] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 + (a + i))] with N hN
  simp only [Function.comp_apply]
  rw [sub_sub_cancel, show N - 1 - (a + i) + 1 + (a + i) = N by omega,
    show N - 1 - (a + i) - m = N - 1 - (a + i + m) by omega]

/-- **Section 5** (`s5:Pr-limit`). As `N → ∞`, `Pr_k{i₁, …, i_s}` approaches `Pr_k^∞{i₁, …, i_s}`. For `s = 1`,
the number of individuals who name an individual drawn at random has in the limit a Poisson distribution
with mean `k`. -/
theorem tendsto_Prk (k s : ℕ) (m : Fin s → ℕ) :
    Tendsto (fun N : ℕ => Prk N k s m) atTop (𝓝 (PrkLimit k s m)) := by
  induction s with
  | zero => simp [Prk, PrkLimit]
  | succ s ih =>
    rcases s with _ | s
    · have h0 : Tendsto (fun n : ℕ => (n : ℝ) * (k / n)) atTop (𝓝 k) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp
      have h1 := (tendsto_choose_mul_pow_of_tendsto_mul_atTop (m 0) h0).comp
        (tendsto_sub_atTop_nat 1)
      rw [mul_comm (Real.exp _)] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [Prk, Nat.cast_sub hN]
    · refine (ih fun t => m t.castSucc).mul ?_
      have h := tendsto_factor k (∑ t : Fin s, m t.castSucc.castSucc) (m (Fin.last s).castSucc)
        (m (Fin.last (s + 1)))
      simpa only [Fin.sum_univ_castSucc (n := s + 1), Fin.sum_univ_castSucc (n := s)] using h

section Variance

/-- If the conditional variances on the second factor of a product are at most `A`, and the variance
of the conditional mean is at most `B`, the variance is at most `A + B`. -/
private lemma variance_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α × β → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {A B : ℝ}
    (hA : ∀ a, Var[fun b => g (a, b); ν] ≤ A) (hB : Var[fun a => ∫ b, g (a, b) ∂ν; μ] ≤ B) :
    Var[g; μ.prod ν] ≤ A + B := by
  have hF : StronglyMeasurable fun a => ∫ b, g (a, b) ∂ν :=
    hg.stronglyMeasurable.integral_prod_right'
  have hF2 : StronglyMeasurable fun a => ∫ b, g (a, b) ^ 2 ∂ν :=
    (hg.pow_const 2).stronglyMeasurable.integral_prod_right'
  have hC0 : ∀ x, |g x ^ 2| ≤ C ^ 2 := fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have hFC : ∀ a, |∫ b, g (a, b) ∂ν| ≤ C := fun a => by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun b => g (a, b)) (C := C)
      (.of_forall fun b => hC (a, b))
  have hF2C : ∀ a, |∫ b, g (a, b) ^ 2 ∂ν| ≤ C ^ 2 := fun a => by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun b => g (a, b) ^ 2)
      (C := C ^ 2) (.of_forall fun b => hC0 (a, b))
  have hL : MemLp g 2 (μ.prod ν) := .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have hLa : ∀ a, MemLp (fun b => g (a, b)) 2 ν := fun a =>
    .of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable C
      (.of_forall fun b => hC (a, b))
  have hLF : MemLp (fun a => ∫ b, g (a, b) ∂ν) 2 μ :=
    .of_bound hF.aestronglyMeasurable C (.of_forall hFC)
  have h1 : ∫ x, g x ^ 2 ∂μ.prod ν = ∫ a, ∫ b, g (a, b) ^ 2 ∂ν ∂μ :=
    integral_prod _ (.of_bound (hg.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall hC0))
  have h2 : ∫ x, g x ∂μ.prod ν = ∫ a, ∫ b, g (a, b) ∂ν ∂μ :=
    integral_prod _ (hL.integrable one_le_two)
  have h3 : ∫ a, ∫ b, g (a, b) ^ 2 ∂ν ∂μ ≤ ∫ a, (A + (∫ b, g (a, b) ∂ν) ^ 2) ∂μ := by
    refine integral_mono (.of_bound hF2.aestronglyMeasurable (C ^ 2) (.of_forall hF2C))
      ((integrable_const A).add hLF.integrable_sq) fun a => ?_
    have h := hA a
    rw [variance_eq_sub (hLa a)] at h
    simp only [Pi.pow_apply] at h
    simp only
    linarith
  rw [integral_add (integrable_const A) hLF.integrable_sq] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  rw [variance_eq_sub hLF] at hB
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply] at hB ⊢
  rw [h1, h2]
  linarith

/-- **The Efron–Stein inequality** in its form for bounded differences: if a function of independent
variables changes by at most `c i` when the `i`th variable is changed, its variance is at most
`∑ i, c i ^ 2`. -/
private lemma variance_pi_le {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, Ω i) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {c : Fin n → ℝ}
    (hc : ∀ i x a, |f (Function.update x i a) - f x| ≤ c i) :
    Var[f; Measure.pi μ] ≤ ∑ i, c i ^ 2 := by
  induction n with
  | zero =>
    have h : f = fun _ => f default := by ext x; rw [Subsingleton.elim x default]
    rw [h, variance_eq_sub (memLp_const _)]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove Ω 0
    have he : MeasurePreserving e (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun i => μ (Fin.succAbove 0 i))) :=
      measurePreserving_piFinSuccAbove μ 0
    have h1 : ∀ a a' y, e.symm (a', y) = Function.update (e.symm (a, y)) 0 a' := fun a a' y => by
      exact (Fin.update_insertNth 0 a a' y).symm
    have h2 : ∀ a y i b, e.symm (a, Function.update y i b) =
        Function.update (e.symm (a, y)) (Fin.succAbove 0 i) b := fun a y i b => by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      exact Fin.insertNth_update ..
    rw [← he.symm.variance_fun_comp hf.aemeasurable, Fin.sum_univ_succAbove _ 0,
      add_comm (c 0 ^ 2)]
    refine variance_prod_le (hf.comp e.symm.measurable) (fun x => hC _) (fun a => ?_) ?_
    · refine ih (fun i => μ (Fin.succAbove 0 i)) (by fun_prop) (fun x => hC _) fun i y b => ?_
      rw [h2]
      exact hc _ _ _
    · have hne : Nonempty (Ω 0) := nonempty_of_isProbabilityMeasure (μ 0)
      obtain ⟨a₀⟩ := hne
      have hint : ∀ a, Integrable (fun y => f (e.symm (a, y)))
          (Measure.pi fun i => μ (Fin.succAbove 0 i)) := fun a =>
        .of_bound (hf.comp (e.symm.measurable.comp measurable_prodMk_left)).aestronglyMeasurable C
          (.of_forall fun y => hC _)
      have h3 : ∀ a, |∫ y, f (e.symm (a, y)) ∂(Measure.pi fun i => μ (Fin.succAbove 0 i)) -
          ∫ y, f (e.symm (a₀, y)) ∂(Measure.pi fun i => μ (Fin.succAbove 0 i))| ≤ c 0 := fun a => by
        rw [← integral_sub (hint a) (hint a₀)]
        have := norm_integral_le_of_norm_le_const
          (μ := Measure.pi fun i => μ (Fin.succAbove 0 i)) (C := c 0)
          (f := fun y => f (e.symm (a, y)) - f (e.symm (a₀, y))) (.of_forall fun y => by
            rw [h1 a₀ a]; exact hc _ _ _)
        rwa [probReal_univ, mul_one] at this
      set F := fun a => ∫ y, f (e.symm (a, y)) ∂(Measure.pi fun i => μ (Fin.succAbove 0 i))
      have hF : Measurable F :=
        (hf.comp e.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
      refine (variance_le_sq_of_bounded (a := F a₀ - c 0) (b := F a₀ + c 0) (.of_forall fun a => ?_)
        hF.aemeasurable).trans_eq (by ring)
      have := abs_le.1 (h3 a)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Chebyshev's inequality** for a sequence of variables: if the means converge to `l` and the
variances to zero, the probability of a deviation of `ε` or more from `l` approaches zero. -/
private lemma tendsto_real_abs_sub_ge {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {X : ∀ N, Ω N → ℝ} {l : ℝ} {v : ℕ → ℝ}
    (hμ : ∀ᶠ N in atTop, IsProbabilityMeasure (μ N)) (hX : ∀ᶠ N in atTop, MemLp (X N) 2 (μ N))
    (hm : Tendsto (fun N => ∫ ω, X N ω ∂μ N) atTop (𝓝 l))
    (hv : ∀ᶠ N in atTop, Var[X N; μ N] ≤ v N) (hv0 : Tendsto v atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (μ N).real {ω | ε ≤ |X N ω - l|}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N => v N / (ε / 2) ^ 2) atTop (𝓝 0) := by simpa using hv0.div_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (.of_forall fun N => measureReal_nonneg) ?_
  have hclose : ∀ᶠ N in atTop, |∫ ω, X N ω ∂μ N - l| < ε / 2 := by
    have := Metric.tendsto_nhds.1 hm (ε / 2) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [hμ, hX, hv, hclose] with N h1 h2 h3 h4
  have h5 : (μ N).real {ω | ε / 2 ≤ |X N ω - ∫ ω, X N ω ∂μ N|} ≤ Var[X N; μ N] / (ε / 2) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by have := variance_nonneg (X N) (μ N); positivity)
      (meas_ge_le_variance_div_sq h2 (by positivity))
  refine (measureReal_mono fun ω hω => ?_).trans (h5.trans (by gcongr))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := abs_sub_le (X N ω) (∫ ω, X N ω ∂μ N) l
  linarith

end Variance

section Sums

/-- Fatou's lemma for sums of nonnegative terms that converge one by one. -/
private lemma eventually_lt_sum {ι : Type*} {S : ℕ → Finset ι} (hS : ∀ i, ∀ᶠ N in atTop, i ∈ S N)
    {b : ℕ → ι → ℝ} {b' : ι → ℝ} {B : ℝ} (h0 : ∀ᶠ N in atTop, ∀ i, 0 ≤ b N i)
    (hb : ∀ i, Tendsto (fun N => b N i) atTop (𝓝 (b' i))) (hB : HasSum b' B) {B' : ℝ}
    (hB' : B' < B) : ∀ᶠ N in atTop, B' < ∑ i ∈ S N, b N i := by
  obtain ⟨F, hF⟩ := ((hB.eventually (lt_mem_nhds hB'))).exists
  have h1 : ∀ᶠ N in atTop, B' < ∑ i ∈ F, b N i :=
    (tendsto_finsetSum F fun i _ => hb i).eventually (lt_mem_nhds hF)
  have h2 : ∀ᶠ N in atTop, F ⊆ S N := (Filter.eventually_all_finset F).2 fun i _ => hS i
  filter_upwards [h0, h1, h2] with N h0 h1 h2
  exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg h2 fun i _ _ => h0 i)

end Sums

private lemma geomSum_succ (s k : ℕ) : geomSum (s + 1) k = geomSum s k + k ^ (s + 1) := by
  rw [geomSum, Finset.sum_Icc_succ_top (by omega), ← geomSum]

private lemma geomSum_succ' (s k : ℕ) : geomSum (s + 1) k = k * (geomSum s k + 1) := by
  induction s with
  | zero => simp [geomSum]
  | succ s ih =>
    rw [geomSum_succ, ih, pow_succ' k (s + 1), ← mul_add, add_right_comm, ← geomSum_succ, ← ih]

section Changes

/-- If two properties agree outside `D`, the numbers of individuals who have them differ by at most
the number of individuals of `D`. -/
private lemma abs_card_filter_sub_le {V : Type*} [Fintype V] [DecidableEq V] {A B : V → Prop}
    [DecidablePred A] [DecidablePred B] {D : Finset V} (h : ∀ i ∉ D, (A i ↔ B i)) :
    |(#(Finset.univ.filter A) : ℝ) - #(Finset.univ.filter B)| ≤ #D := by
  have key : ∀ (A B : V → Prop) [DecidablePred A] [DecidablePred B], (∀ i ∉ D, (A i ↔ B i)) →
      (#(Finset.univ.filter A) : ℝ) ≤ #(Finset.univ.filter B) + #D := by
    intro A B _ _ h
    have h1 : Finset.univ.filter A ⊆ Finset.univ.filter B ∪ D := fun i hi => by
      by_cases hD : i ∈ D
      · exact Finset.mem_union_right _ hD
      · simpa [hD, ← h i hD] using hi
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [abs_le]
  constructor
  · linarith [key B A fun i hi => (h i hi).symm]
  · linarith [key A B h]

open Classical in
private lemma ncard_eq_card_filter {V : Type*} [Fintype V] (S : Set V) :
    S.ncard = #(Finset.univ.filter (· ∈ S)) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext; simp

variable {V : Type*} [DecidableEq V] (P P' : Population V k)

private lemma card_step_le (i : V) (t : ℕ) : #(P.step i t) ≤ k ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    refine (Finset.card_biUnion_le_card_mul _ _ k fun u _ => (P.card_names u).le).trans ?_
    gcongr

/-- At most `1 + c_{sk}` individuals are within `s` steps of an individual. -/
private lemma card_within_le (s : ℕ) (i : V) : #(P.within s i) ≤ 1 + geomSum s k := by
  induction s with
  | zero => simp [geomSum]
  | succ s ih =>
    rw [P.within_succ, geomSum_succ, ← add_assoc]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (card_step_le P i _))

private lemma step_succ_front (u : V) (t : ℕ) :
    P.step u (t + 1) = (P.names u).biUnion fun v => P.step v t := by
  induction t with
  | zero => ext; simp
  | succ t ih =>
    change (P.step u (t + 1)).biUnion P.names = _
    rw [ih, Finset.biUnion_biUnion]
    rfl

/-- Those within `t + 1` steps of `u` are `u` and those within `t` steps of an individual whom he
names. -/
private lemma mem_within_succ_front {t : ℕ} {u i : V} :
    i ∈ P.within (t + 1) u ↔ i = u ∨ ∃ v ∈ P.names u, i ∈ P.within t v := by
  simp only [Population.mem_within]
  constructor
  · rintro ⟨r, hr, hi⟩
    rcases r with _ | r
    · exact .inl (by simpa using hi)
    · rw [step_succ_front, Finset.mem_biUnion] at hi
      obtain ⟨v, hv, hi⟩ := hi
      exact .inr ⟨v, hv, r, by omega, hi⟩
  · rintro (rfl | ⟨v, hv, r, hr, hi⟩)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨r + 1, by omega, by rw [step_succ_front]; exact Finset.mem_biUnion.2 ⟨v, hv, hi⟩⟩

variable {P P'}

/-- When only the individual `j` changes the names he gives, the individuals from whom `i` is
reached are the same if `i` is within `s` steps of `j` neither before nor after the change. -/
private lemma mem_within_iff_of_change {j i : V} (h : ∀ u, u ≠ j → P.names u = P'.names u) {s : ℕ}
    (h1 : i ∉ P.within s j) (h2 : i ∉ P'.within s j) {t : ℕ} (ht : t ≤ s) (u : V) :
    i ∈ P.within t u ↔ i ∈ P'.within t u := by
  induction t generalizing u with
  | zero => simp
  | succ t ih =>
    by_cases hu : u = j
    · subst hu
      exact iff_of_false (fun hi => h1 (P.within_mono ht _ hi))
        fun hi => h2 (P'.within_mono ht _ hi)
    · rw [mem_within_succ_front, mem_within_succ_front, h u hu]
      exact or_congr_right (exists_congr fun v => and_congr_right fun _ => ih (by omega) v)

variable [Fintype V]

private lemma mem_minusSteps {i : V} (t : ℕ) :
    (∀ u ∈ (P.minusSteps i t).1, i ∈ P.within t u) ∧
      (P.minusSteps i t).2 ⊆ (P.minusSteps i t).1 := by
  induction t with
  | zero => simp [Population.minusSteps]
  | succ t ih =>
    simp only [Population.minusSteps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.subset_union_right, and_true]
    rintro u (hu | ⟨-, v, hv, huv⟩)
    · exact P.within_mono t.le_succ _ (ih.1 u hu)
    · exact (mem_within_succ_front P).2 (.inr ⟨v, huv, ih.1 v (ih.2 hv)⟩)

/-- When only the individual `j` changes the names he gives, the steps minus `1, …, s` of `i` are
the same if `i` is within `s` steps of `j` neither before nor after the change. -/
private lemma minusSteps_eq_of_change {j i : V} (h : ∀ u, u ≠ j → P.names u = P'.names u) {s : ℕ}
    (h1 : i ∉ P.within s j) (h2 : i ∉ P'.within s j) {t : ℕ} (ht : t ≤ s) :
    P.minusSteps i t = P'.minusSteps i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := ih (by omega)
    have h3 : j ∉ (P.minusSteps i (t + 1)).1 := fun hj =>
      h1 (P.within_mono ht _ ((mem_minusSteps _).1 j hj))
    have h4 : j ∉ (P'.minusSteps i (t + 1)).1 := fun hj =>
      h2 (P'.within_mono ht _ ((mem_minusSteps _).1 j hj))
    have key : (Finset.univ.filter fun u =>
          u ∉ (P.minusSteps i t).1 ∧ ∃ v ∈ (P.minusSteps i t).2, v ∈ P.names u) =
        Finset.univ.filter fun u =>
          u ∉ (P'.minusSteps i t).1 ∧ ∃ v ∈ (P'.minusSteps i t).2, v ∈ P'.names u := by
      ext u
      by_cases hu : u = j
      · subst hu
        refine iff_of_false (fun hj => h3 ?_) fun hj => h4 ?_
        · exact Finset.mem_union_right _ hj
        · exact Finset.mem_union_right _ hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h u hu, hs]
    simp only [Population.minusSteps]
    rw [key, hs]

/-- A change of the names given by one individual changes the proportion of the individuals with a
given profile by at most `2 (1 + c_{sk}) / N`. -/
private lemma abs_profileProportion_sub_le {j : V} (h : ∀ u, u ≠ j → P.names u = P'.names u) (s : ℕ)
    (m : Fin s → ℕ) : |P.profileProportion s m - P'.profileProportion s m| ≤
      2 * (1 + geomSum s k) / Fintype.card V := by
  rw [Population.profileProportion, Population.profileProportion, ← sub_div, abs_div, Nat.abs_cast]
  gcongr
  refine (abs_card_filter_sub_le (D := P.within s j ∪ P'.within s j) fun i hi => ?_).trans ?_
  · rw [Finset.mem_union, not_or] at hi
    refine forall_congr' fun t => ?_
    rw [Population.minusStep, Population.minusStep, minusSteps_eq_of_change h hi.1 hi.2 (by omega)]
  · have h1 := (Finset.card_union_le (P.within s j) (P'.within s j)).trans
      (Nat.add_le_add (card_within_le P s j) (card_within_le P' s j))
    rw [two_mul]
    exact_mod_cast h1

/-- A change of the names given by one individual changes the proportion of the individuals
interviewed by at most `2 (1 + c_{sk}) / N`. -/
private lemma abs_interviewed_sub_le {j : V} (h : ∀ u, u ≠ j → P.names u = P'.names u) (s : ℕ)
    (S : Set V) : |((P.interviewed S s).ncard : ℝ) / Fintype.card V -
      ((P'.interviewed S s).ncard : ℝ) / Fintype.card V| ≤
        2 * (1 + geomSum s k) / Fintype.card V := by
  classical
  rw [← sub_div, abs_div, Nat.abs_cast]
  gcongr
  rw [ncard_eq_card_filter, ncard_eq_card_filter]
  refine (abs_card_filter_sub_le (D := P.within s j ∪ P'.within s j) fun i hi => ?_).trans ?_
  · rw [Finset.mem_union, not_or] at hi
    rw [P.mem_interviewed_iff, P'.mem_interviewed_iff]
    exact exists_congr fun u => and_congr_right fun _ =>
      mem_within_iff_of_change h hi.1 hi.2 le_rfl u
  · have h1 := (Finset.card_union_le (P.within s j) (P'.within s j)).trans
      (Nat.add_le_add (card_within_le P s j) (card_within_le P' s j))
    rw [two_mul]
    exact_mod_cast h1

/-- When one individual enters or leaves the initial sample, the proportion of the individuals
interviewed changes by at most `(1 + c_{sk}) / N`. -/
private lemma abs_interviewed_sub_le' {j : V} {S S' : Set V} (h : ∀ u, u ≠ j → (u ∈ S ↔ u ∈ S'))
    (s : ℕ) : |((P.interviewed S s).ncard : ℝ) / Fintype.card V -
      ((P.interviewed S' s).ncard : ℝ) / Fintype.card V| ≤ (1 + geomSum s k) / Fintype.card V := by
  classical
  rw [← sub_div, abs_div, Nat.abs_cast]
  gcongr
  rw [ncard_eq_card_filter, ncard_eq_card_filter]
  refine (abs_card_filter_sub_le (D := P.within s j) fun i hi => ?_).trans ?_
  · rw [P.mem_interviewed_iff, P.mem_interviewed_iff]
    refine exists_congr fun u => ?_
    by_cases hu : u = j
    · subst hu; exact iff_of_false (fun h => hi h.2) fun h => hi h.2
    · rw [h u hu]
  · exact_mod_cast card_within_le P s j

end Changes

section Laws

private instance (V : Type*) (k : ℕ) : DiscreteMeasurableSpace (Population V k) :=
  ⟨fun _ => trivial⟩

private instance (V : Type*) [Finite V] (k : ℕ) : Finite (Population V k) :=
  Finite.of_injective Population.names fun _ _ h => Population.ext h

/-- The sets of `k` individuals other than `i`. -/
private def choices (V : Type*) (k : ℕ) (i : V) : Set (Finset V) := {A | i ∉ A ∧ #A = k}

private lemma ncard_choices {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (i : V) :
    (choices V k i).ncard = (Fintype.card V - 1).choose k := by
  have h : choices V k i = (Finset.powersetCard k (Finset.univ.erase i) : Finset (Finset V)) := by
    ext A
    simp only [choices, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_erase]
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma uniformOn_real {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s t : Set Ω) : (uniformOn s).real t = ((s ∩ t).ncard : ℝ) / s.ncard := by
  classical
  have := Fintype.ofFinite Ω
  have h := uniformOn_apply_finset (s := s.toFinset) (t := t.toFinset)
  rw [Set.coe_toFinset, Set.coe_toFinset] at h
  rw [measureReal_def, h, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← Set.toFinset_inter, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']

/-- Under the naming at random, the variance of a function that changes by at most `c` when one
individual changes the names he gives is at most `N c ^ 2`. -/
private lemma variance_randomChoices_le {N : ℕ} (hk : k < N) {f : Population (Fin N) k → ℝ} {c : ℝ}
    (hc : ∀ j P P', (∀ u, u ≠ j → P.names u = P'.names u) → |f P - f P'| ≤ c) :
    Var[f; randomChoices (Fin N) k] ≤ N * c ^ 2 := by
  let _ : MeasurableSpace (Finset (Fin N)) := ⊤
  have : DiscreteMeasurableSpace (Finset (Fin N)) := ⟨fun _ => trivial⟩
  have hk' : k < Fintype.card (Fin N) := by simpa using hk
  obtain ⟨hprob, hlaw⟩ := randomChoices_apply hk'
  have hpos : 0 < (N - 1).choose k := Nat.choose_pos (by omega)
  have hchoose : ∀ i : Fin N, (choices (Fin N) k i).ncard = (N - 1).choose k := fun i => by
    simpa using ncard_choices k i
  have hne : ∀ i : Fin N, (choices (Fin N) k i).Nonempty := fun i => by
    rw [← Set.ncard_pos (Set.toFinite _), hchoose]; exact hpos
  have : ∀ i : Fin N, IsProbabilityMeasure (uniformOn (choices (Fin N) k i)) := fun i =>
    isProbabilityMeasure_uniformOn (Set.toFinite _) (hne i)
  have hnames : Measurable (Population.names : Population (Fin N) k → _) := .of_discrete
  have hmap : (randomChoices (Fin N) k).map Population.names =
      Measure.pi fun i => uniformOn (choices (Fin N) k i) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := randomChoices (Fin N) k)
      hnames.aemeasurable).2 hprob
    refine Measure.ext_of_measureReal_singleton fun h => ?_
    rw [map_measureReal_apply hnames (measurableSet_singleton _), measureReal_def (Measure.pi _),
      Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, uniformOn_real, hchoose]
    have := hlaw fun i => {h i}
    rw [Fintype.card_fin] at this
    convert this using 2
    · ext P; simp [funext_iff]
    · congr 3
      ext A
      simp only [choices, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      tauto
  choose d hd using hne
  classical
  let r : (Fin N → Finset (Fin N)) → Population (Fin N) k := fun h =>
    { names := fun i => if h i ∈ choices (Fin N) k i then h i else d i
      notMem_names := fun i => by
        split_ifs with hi
        · exact hi.1
        · exact (hd i).1
      card_names := fun i => by
        split_ifs with hi
        · exact hi.2
        · exact (hd i).2 }
  have hr : ∀ P : Population (Fin N) k, r P.names = P := fun P => by
    ext1; funext i
    exact ite_eq_left ⟨P.notMem_names i, P.card_names i⟩
  have h1 : Var[f; randomChoices (Fin N) k] =
      Var[fun h => f (r h); Measure.pi fun i => uniformOn (choices (Fin N) k i)] := by
    rw [← hmap, variance_map Measurable.of_discrete.aemeasurable hnames.aemeasurable]
    congr 1
    ext P
    simp [hr]
  obtain ⟨C, hC⟩ := (Set.finite_range fun P => |f P|).bddAbove
  rw [h1]
  refine (variance_pi_le _ .of_discrete (C := C) (fun x => hC ⟨r x, rfl⟩) (c := fun _ => c)
    fun i x a => hc i _ _ fun u hu => ?_).trans_eq (by simp)
  simp only [r, Function.update_of_ne hu]

/-- For a binomial sample, the variance of a function that changes by at most `c` when one
individual enters or leaves the sample is at most `N c ^ 2`. -/
private lemma variance_setBernoulli_le {N : ℕ} {f : Set (Fin N) → ℝ} {c : ℝ}
    (hc : ∀ j S S', (∀ u, u ≠ j → (u ∈ S ↔ u ∈ S')) → |f S - f S'| ≤ c) :
    Var[f; setBer(Set.univ, p)] ≤ N * c ^ 2 := by
  have hs : Measurable fun q : Fin N → Prop => {i | q i} :=
    measurable_set_iff.2 fun i => measurable_pi_apply i
  obtain ⟨C, hC⟩ := (Set.finite_range fun S => |f S|).bddAbove
  rw [setBernoulli_eq_map, variance_map Measurable.of_discrete.aemeasurable hs.aemeasurable,
    Measure.infinitePi_eq_pi]
  refine (variance_pi_le _ .of_discrete (C := C) (fun x => hC ⟨_, rfl⟩) (c := fun _ => c)
    fun i x a => hc i _ _ fun u hu => ?_).trans_eq (by simp)
  simp [Function.update_of_ne hu]

end Laws

section PoissonSums

/-- The number of individuals on step minus `s` in the profile `m`; step minus zero has one. -/
private def lastSize : (s : ℕ) → (Fin s → ℕ) → ℕ
  | 0, _ => 1
  | s + 1, m => m (Fin.last s)

private lemma PrkLimit_succ (k s : ℕ) (m : Fin s → ℕ) (i : ℕ) :
    PrkLimit k (s + 1) (Fin.snoc (α := fun _ => ℕ) m i) =
      PrkLimit k s m * (((k : ℝ) * lastSize s m) ^ i * Real.exp (-(k * lastSize s m)) / i !) := by
  rcases s with _ | s
  · simp [PrkLimit, lastSize, Fin.snoc]
  · simp only [PrkLimit, lastSize, Fin.snoc_castSucc, Fin.snoc_last]

private lemma PrkLimit_nonneg (k s : ℕ) (m : Fin s → ℕ) : 0 ≤ PrkLimit k s m := by
  induction s with
  | zero => simp [PrkLimit]
  | succ s ih =>
    rw [← Fin.snoc_init_self m, PrkLimit_succ]
    exact mul_nonneg (ih _) (by positivity)

/-- Summation over the last coordinate first, for a function with nonnegative values. -/
private lemma hasSum_snoc {f : (Fin (s + 1) → ℕ) → ℝ} (h0 : ∀ m, 0 ≤ f m) {F : (Fin s → ℕ) → ℝ}
    {a : ℝ} (h1 : ∀ m, HasSum (fun i => f (Fin.snoc (α := fun _ => ℕ) m i)) (F m))
    (h2 : HasSum F a) : HasSum f a := by
  let e : (Fin s → ℕ) × ℕ ≃ (Fin (s + 1) → ℕ) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ℕ)
  rw [← e.hasSum_iff]
  have hs : Summable (f ∘ e) := by
    refine (summable_prod_of_nonneg fun x => h0 _).2 ⟨fun m => (h1 m).summable, ?_⟩
    exact h2.summable.congr fun m => (h1 m).tsum_eq.symm
  have h3 := hs.hasSum.prod_fiberwise h1
  rw [← h3.unique h2]
  exact hs.hasSum

/-- The generating function of the Poisson distribution. -/
private lemma hasSum_pow_poisson (r w : ℝ) :
    HasSum (fun i : ℕ => w ^ i * (r ^ i * Real.exp (-r) / i !)) (Real.exp (-(r * (1 - w)))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r * w)).mul_right (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · ext i; rw [mul_pow]; ring
  · congr 1; ring

/-- The mean of the Poisson distribution. -/
private lemma hasSum_mul_poisson (r : ℝ) :
    HasSum (fun i : ℕ => (i : ℝ) * (r ^ i * Real.exp (-r) / i !)) r := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_pow_poisson r 1).mul_left r
  simp only [one_pow, one_mul, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  convert h using 1
  · ext i
    have h1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast at h1 ⊢
    field_simp
    ring
  · simp

/-- The generating function of the limits `Pr_k^∞{i₁, …, i_s}`, in which the last coordinate has a
weight `w` of its own. -/
private lemma hasSum_pow_PrkLimit (k s : ℕ) {z : ℝ} (hz : 0 ≤ z) {w : ℝ} (hw : 0 ≤ w) :
    HasSum (fun m : Fin s → ℕ => z ^ (∑ t, m t) * w ^ lastSize s m * PrkLimit k s m)
      ((fun q => Real.exp (-(k * (1 - z * q))))^[s] w) := by
  induction s generalizing w with
  | zero => simp [lastSize, PrkLimit]
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    refine hasSum_snoc (fun m => by have := PrkLimit_nonneg k (s + 1) m; positivity) (fun m => ?_)
      (ih (Real.exp_nonneg _))
    have h := (hasSum_pow_poisson (k * lastSize s m) (z * w)).mul_left
      (z ^ (∑ t, m t) * PrkLimit k s m)
    convert h using 1
    · ext i
      rw [PrkLimit_succ, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, lastSize, pow_add, mul_pow]
      ring
    · rw [← Real.exp_natCast_mul]
      rw [show -((k : ℝ) * lastSize s m * (1 - z * w)) = lastSize s m * -(k * (1 - z * w)) by ring]
      ring

private lemma limitProportion_eq_iterate (k s : ℕ) (p : I) :
    limitProportion k p s =
      1 - (1 - p) * (fun q => Real.exp (-(k * (1 - (1 - (p : ℝ)) * q))))^[s] 1 := by
  induction s with
  | zero => simp [limitProportion]
  | succ s ih => rw [limitProportion, ih, Function.iterate_succ_apply']

private lemma hasSum_limitProportion (k s : ℕ) (p : I) :
    HasSum (fun m : Fin s → ℕ => (1 - (p : ℝ)) ^ (∑ t, m t) * PrkLimit k s m)
      ((fun q => Real.exp (-(k * (1 - (1 - (p : ℝ)) * q))))^[s] 1) := by
  simpa using hasSum_pow_PrkLimit k s (z := 1 - p) (by linarith [p.2.2]) zero_le_one

/-- The limits `Pr_k^∞{i₁, …, i_s}` sum to one. -/
private lemma hasSum_PrkLimit (k s : ℕ) : HasSum (PrkLimit k s) 1 := by
  have h := hasSum_limitProportion k s 0
  have h1 : (fun q => Real.exp (-(k * (1 - (1 - ((0 : I) : ℝ)) * q))))^[s] 1 = 1 :=
    Function.iterate_fixed (by simp) s
  rw [h1] at h
  simpa using h

/-- The mean of the last coordinate for the limits `Pr_k^∞{i₁, …, i_s}`. -/
private lemma hasSum_lastSize_mul_PrkLimit (k s : ℕ) :
    HasSum (fun m : Fin s → ℕ => (lastSize s m : ℝ) * PrkLimit k s m) ((k : ℝ) ^ s) := by
  induction s with
  | zero => simp [lastSize, PrkLimit]
  | succ s ih =>
    refine hasSum_snoc (fun m => by have := PrkLimit_nonneg k (s + 1) m; positivity) (fun m => ?_)
      (F := fun m => k * (lastSize s m * PrkLimit k s m)) (by rw [pow_succ']; exact ih.mul_left _)
    have h := (hasSum_mul_poisson (k * lastSize s m)).mul_left (PrkLimit k s m)
    convert h using 1
    · ext i
      rw [PrkLimit_succ]
      simp only [lastSize, Fin.snoc_last]
      ring
    · ring

/-- The mean of `i₁ + ⋯ + i_s` for the limits `Pr_k^∞{i₁, …, i_s}` is `c_{sk}`. -/
private lemma hasSum_sum_mul_PrkLimit (k s : ℕ) :
    HasSum (fun m : Fin s → ℕ => ((∑ t, m t : ℕ) : ℝ) * PrkLimit k s m) (geomSum s k) := by
  induction s with
  | zero => simp [geomSum]
  | succ s ih =>
    have hc : (geomSum (s + 1) k : ℝ) = geomSum s k + k * k ^ s := by
      rw [geomSum_succ]; push_cast; ring
    rw [hc]
    refine hasSum_snoc (fun m => by have := PrkLimit_nonneg k (s + 1) m; positivity) (fun m => ?_)
      (F := fun m => ((∑ t, m t : ℕ) : ℝ) * PrkLimit k s m + k * (lastSize s m * PrkLimit k s m))
      (ih.add ((hasSum_lastSize_mul_PrkLimit k s).mul_left _))
    have h1 := (hasSum_pow_poisson (k * lastSize s m) 1).mul_left
      (((∑ t, m t : ℕ) : ℝ) * PrkLimit k s m)
    have h2 := (hasSum_mul_poisson (k * lastSize s m)).mul_left (PrkLimit k s m)
    convert h1.add h2 using 1
    · ext i
      rw [PrkLimit_succ, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      ring
    · simp; ring

end PoissonSums

section Convergence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma profileProportion_nonneg (P : Population V k) (s : ℕ) (m : Fin s → ℕ) :
    0 ≤ P.profileProportion s m := by
  rw [Population.profileProportion]; positivity

private lemma influenceProportion_eq_zero (P : Population V k) (s : ℕ) {i : ℕ}
    (hi : Fintype.card V ≤ i) : P.influenceProportion s i = 0 := by
  rw [Population.influenceProportion, Finset.filter_eq_empty_iff.2, Finset.card_empty,
    Nat.cast_zero, zero_div]
  rintro v - hv
  have h : #{j | j ≠ v ∧ v ∈ P.within s j} < Fintype.card V := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h => ?_)
    have h1 := Finset.mem_univ v
    rw [← h] at h1
    simp at h1
  rw [← hv] at hi
  exact absurd h (not_lt.2 hi)

private lemma profileProportion_eq_zero (P : Population V k) (s : ℕ) {m : Fin s → ℕ}
    (hm : Fintype.card V ≤ ∑ t, m t) : P.profileProportion s m = 0 := by
  refine le_antisymm ?_ (profileProportion_nonneg P s m)
  rw [← influenceProportion_eq_zero P s hm, ← sum_profileProportion]
  exact Finset.single_le_sum (fun m _ => profileProportion_nonneg P s m)
    (Finset.mem_piAntidiag.2 ⟨rfl, by simp⟩)

/-- The mean over the individuals of a function of the influence score, by profiles and by
scores. -/
private lemma sum_mul_profileProportion (P : Population V k) (s : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range (Fintype.card V),
        g (∑ t, m t) * P.profileProportion s m =
      ∑ i ∈ Finset.range (Fintype.card V), g i * P.influenceProportion s i := by
  set S := (Fintype.piFinset fun _ : Fin s => Finset.range (Fintype.card V)).filter
    fun m => ∑ t, m t < Fintype.card V with hS
  have h1 : ∑ m ∈ S, g (∑ t, m t) * P.profileProportion s m =
      ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range (Fintype.card V),
        g (∑ t, m t) * P.profileProportion s m := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm' => ?_
    rw [profileProportion_eq_zero P s, mul_zero]
    by_contra! h
    exact hm' (Finset.mem_filter.2 ⟨hm, h⟩)
  rw [← h1, ← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin s → ℕ => ∑ t, m t)
    (t := Finset.range (Fintype.card V)) fun m hm =>
      Finset.mem_range.2 (Finset.mem_filter.1 hm).2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sum_profileProportion, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun m hm => by rw [(Finset.mem_piAntidiag.1 hm).1]
  ext m
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_piAntidiag,
    Finset.mem_univ, implies_true, and_true]
  refine ⟨fun h => h.2, fun h => ⟨⟨fun t => ?_, ?_⟩, h⟩⟩
  · exact (Finset.single_le_sum (fun t _ => (m t).zero_le) (Finset.mem_univ t)).trans_lt
      (h ▸ Finset.mem_range.1 hi)
  · exact h ▸ Finset.mem_range.1 hi

private lemma eventually_isProbabilityMeasure (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, IsProbabilityMeasure (randomChoices (Fin N) k) := by
  filter_upwards [eventually_gt_atTop k] with N hN
  exact (randomChoices_apply (V := Fin N) (by simpa using hN)).1

private lemma eventually_Prk_eq (k s : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ m : Fin s → ℕ,
    ∫ P, P.profileProportion s m ∂randomChoices (Fin N) k = Prk N k s m := by
  filter_upwards [eventually_ge_atTop (k + 2)] with N hN m
  have := integral_profileProportion (V := Fin N) (k := k) (by simp; omega) (by simp; omega) s m
  rwa [Fintype.card_fin] at this

private lemma eventually_Prk_nonneg (k s : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ m : Fin s → ℕ,
    0 ≤ Prk N k s m := by
  filter_upwards [eventually_Prk_eq k s] with N hN m
  rw [← hN]
  exact integral_nonneg fun P => profileProportion_nonneg P s m

private lemma eventually_mem_piFinset_range (s : ℕ) (m : Fin s → ℕ) :
    ∀ᶠ N : ℕ in atTop, m ∈ Fintype.piFinset fun _ : Fin s => Finset.range N := by
  simp only [Fintype.mem_piFinset, Finset.mem_range]
  exact Filter.eventually_all.2 fun t => eventually_gt_atTop (m t)

/-- The mean over the individuals of a function of the influence score has the expected value given
by the probabilities `Pr_k{i₁, …, i_s}`. -/
private lemma eventually_integral_sum (k s : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ g : ℕ → ℝ,
    ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range N, g (∑ t, m t) * Prk N k s m =
      ∫ P, ∑ i ∈ Finset.range N, g i * P.influenceProportion s i ∂randomChoices (Fin N) k := by
  filter_upwards [eventually_Prk_eq k s, eventually_isProbabilityMeasure k] with N hN hp g
  have h : ∀ P : Population (Fin N) k, ∑ i ∈ Finset.range N, g i * P.influenceProportion s i =
      ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range N,
        g (∑ t, m t) * P.profileProportion s m := fun P => by
    simpa using (sum_mul_profileProportion P s g).symm
  simp_rw [h]
  rw [integral_finsetSum _ fun m _ => integrable_of_finite' _]
  exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul, hN]

private lemma eventually_sum_Prk (k s : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range N, Prk N k s m = 1 := by
  filter_upwards [eventually_integral_sum k s, eventually_isProbabilityMeasure k,
    eventually_ge_atTop 1] with N hN hp hN1
  have := hN fun _ => 1
  simp only [one_mul] at this
  have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
  have h1 : ∀ P : Population (Fin N) k, ∑ i ∈ Finset.range N, P.influenceProportion s i = 1 :=
    fun P => by simpa using sum_influenceProportion P s
  simp_all

/-- A sum of `N` squares of numbers of order `1 / N` approaches zero. -/
private lemma tendsto_natCast_mul_div_sq (c : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (c / N) ^ 2) atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat (c ^ 2)).congr fun N => ?_
  rcases eq_or_ne (N : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- The expected proportion of the population interviewed approaches `I_s`. -/
private lemma tendsto_integral_proportion (k s : ℕ) (p : I) :
    Tendsto (fun N : ℕ => ∫ P, ∫ S, ((P.interviewed S s).ncard : ℝ) / N ∂setBer(Set.univ, p)
      ∂randomChoices (Fin N) k) atTop (𝓝 (limitProportion k p s)) := by
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  have hT := hasSum_limitProportion k s p
  have hsum : Tendsto (fun N : ℕ => ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range N,
      (1 - (p : ℝ)) ^ (∑ t, m t) * Prk N k s m) atTop
      (𝓝 ((fun q => Real.exp (-(k * (1 - (1 - (p : ℝ)) * q))))^[s] 1)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact eventually_lt_sum (eventually_mem_piFinset_range s)
        (b := fun N m => (1 - (p : ℝ)) ^ (∑ t, m t) * Prk N k s m)
        ((eventually_Prk_nonneg k s).mono fun N hN m => mul_nonneg (by positivity) (hN m))
        (fun m => (tendsto_Prk k s m).const_mul _) hT ha
    · have h1 := eventually_lt_sum (eventually_mem_piFinset_range s)
        (b := fun N m => Prk N k s m - (1 - (p : ℝ)) ^ (∑ t, m t) * Prk N k s m)
        ((eventually_Prk_nonneg k s).mono fun N hN m => by
          have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := ∑ t, m t) hq0 hq1) (hN m)
          linarith)
        (fun m => (tendsto_Prk k s m).sub ((tendsto_Prk k s m).const_mul _))
        ((hasSum_PrkLimit k s).sub hT) (sub_lt_sub_left ha 1)
      filter_upwards [h1, eventually_sum_Prk k s] with N h1 h2
      rw [Finset.sum_sub_distrib, h2] at h1
      linarith
  rw [limitProportion_eq_iterate]
  refine (tendsto_const_nhds.sub (hsum.const_mul (1 - (p : ℝ)))).congr' ?_
  filter_upwards [eventually_Prk_eq k s, eventually_gt_atTop k] with N h1 h2
  have := integral_proportion (V := Fin N) (k := k) (p := p) (by simpa using h2) s
  rw [Fintype.card_fin] at this
  rw [this]
  simp_rw [h1]

end Convergence

/-- **Section 5** (`s5:conv-b`). `b_k(i₁, …, i_s)` converges in probability to `Pr_k^∞{i₁, …, i_s}`. -/
theorem profileProportion_tendsto (k s : ℕ) (m : Fin s → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (randomChoices (Fin N) k).real
      {P | ε ≤ |P.profileProportion s m - PrkLimit k s m|}) atTop (𝓝 0) := by
  refine tendsto_real_abs_sub_ge (X := fun N P => P.profileProportion s m)
    (eventually_isProbabilityMeasure k) ?_ ?_ ?_
    (tendsto_natCast_mul_div_sq (2 * (1 + geomSum s k))) hε
  · filter_upwards [eventually_isProbabilityMeasure k] with N hN
    exact memLp_two_of_finite _
  · refine (tendsto_Prk k s m).congr' ?_
    filter_upwards [eventually_Prk_eq k s] with N hN
    exact (hN m).symm
  · filter_upwards [eventually_gt_atTop k] with N hN
    refine variance_randomChoices_le hN fun j P P' h => ?_
    simpa using abs_profileProportion_sub_le h s m

/-- **Section 5** (`s5:conv-mean`). The mean influence score
`∑ (i₁ + ⋯ + i_s) b_k(i₁, …, i_s) = ∑_i i b_{sk}(i)` converges in probability to
`c_{sk} = k + k ^ 2 + ⋯ + k ^ s`, which is an upper bound for it. -/
theorem mean_influence_tendsto (k s : ℕ) :
    (∀ (N : ℕ) (P : Population (Fin N) k),
      ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range N,
          ((∑ t, m t : ℕ) : ℝ) * P.profileProportion s m =
        ∑ i ∈ Finset.range N, i * P.influenceProportion s i) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => (randomChoices (Fin N) k).real
      {P | ε ≤ |∑ i ∈ Finset.range N, i * P.influenceProportion s i - geomSum s k|}) atTop (𝓝 0) := by
  refine ⟨fun N P => ?_, fun ε hε => ?_⟩
  · simpa using sum_mul_profileProportion P s fun i => (i : ℝ)
  have hle : ∀ (N : ℕ) (P : Population (Fin N) k),
      ∑ i ∈ Finset.range N, i * P.influenceProportion s i ≤ geomSum s k := fun N P => by
    simpa using sum_mul_influenceProportion_le P s
  have hmean : Tendsto (fun N : ℕ => (geomSum s k - ∫ P : Population (Fin N) k,
      ∑ i ∈ Finset.range N, i * P.influenceProportion s i ∂randomChoices (Fin N) k) / ε)
      atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => ∫ P : Population (Fin N) k,
        ∑ i ∈ Finset.range N, i * P.influenceProportion s i ∂randomChoices (Fin N) k) atTop
        (𝓝 (geomSum s k)) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have h1 := eventually_lt_sum (eventually_mem_piFinset_range s)
          (b := fun N m => ((∑ t, m t : ℕ) : ℝ) * Prk N k s m)
          ((eventually_Prk_nonneg k s).mono fun N hN m => mul_nonneg (Nat.cast_nonneg _) (hN m))
          (fun m => (tendsto_Prk k s m).const_mul _) (hasSum_sum_mul_PrkLimit k s) ha
        filter_upwards [h1, eventually_integral_sum k s] with N h1 h2
        rwa [h2 fun i => (i : ℝ)] at h1
      · filter_upwards [eventually_isProbabilityMeasure k] with N hN
        refine lt_of_le_of_lt ?_ ha
        have := integral_mono (μ := randomChoices (Fin N) k) (integrable_of_finite' _)
          (integrable_const (geomSum s k : ℝ)) (hle N)
        simpa using this
    simpa using ((tendsto_const_nhds (x := (geomSum s k : ℝ))).sub h).div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmean
    (.of_forall fun N => measureReal_nonneg) ?_
  filter_upwards [eventually_isProbabilityMeasure k] with N hN
  have h := mul_meas_ge_le_integral_of_nonneg (μ := randomChoices (Fin N) k)
    (f := fun P => geomSum s k - ∑ i ∈ Finset.range N, i * P.influenceProportion s i)
    (.of_forall fun P => sub_nonneg.2 (hle N P)) (integrable_of_finite' _) ε
  rw [integral_sub (integrable_const _) (integrable_of_finite' _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [le_div_iff₀ hε, mul_comm]
  convert h using 5 with P
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle N P))]

/-- **Section 5** (`s5:Is-sum`). The limit of the proportion interviewed is
`1 - (1 - p) ∑ (1 - p) ^ (i₁ + ⋯ + i_s) Pr_k^∞{i₁, …, i_s}`, where the sum is over all `i₁, …, i_s`, and it is
given by the recursion for `I_s`. -/
theorem limitProportion_eq_tsum (k s : ℕ) (p : I) :
    Summable (fun m : Fin s → ℕ => (1 - (p : ℝ)) ^ (∑ t, m t) * PrkLimit k s m) ∧
      limitProportion k p s =
        1 - (1 - p) * ∑' m : Fin s → ℕ, (1 - (p : ℝ)) ^ (∑ t, m t) * PrkLimit k s m := by
  have h := hasSum_limitProportion k s p
  exact ⟨h.summable, by rw [h.tsum_eq, limitProportion_eq_iterate]⟩

/-- **Section 5** (`s5:conv-prop`). The proportion of the population interviewed in an `s` stage `k` name
snowball sample converges in probability to `I_s`, when the choices are random and the initial sample is
binomial and independent of them. -/
theorem proportion_interviewed_tendsto (k s : ℕ) (p : I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => ((randomChoices (Fin N) k).prod setBer((Set.univ : Set (Fin N)), p)).real
      {x | ε ≤ |((x.1.interviewed x.2 s).ncard : ℝ) / N - limitProportion k p s|}) atTop (𝓝 0) := by
  have hv0 := (tendsto_natCast_mul_div_sq (1 + geomSum s k)).add
    (tendsto_natCast_mul_div_sq (2 * (1 + geomSum s k)))
  rw [add_zero] at hv0
  refine tendsto_real_abs_sub_ge
    (μ := fun N => (randomChoices (Fin N) k).prod setBer((Set.univ : Set (Fin N)), p))
    (X := fun N x => ((x.1.interviewed x.2 s).ncard : ℝ) / N) ?_ ?_ ?_ ?_ hv0 hε
  · filter_upwards [eventually_isProbabilityMeasure k] with N hN
    infer_instance
  · filter_upwards [eventually_isProbabilityMeasure k] with N hN
    exact memLp_two_of_finite _
  · refine (tendsto_integral_proportion k s p).congr' ?_
    filter_upwards [eventually_isProbabilityMeasure k] with N hN
    exact (integral_prod
      (μ := randomChoices (Fin N) k) (ν := setBer((Set.univ : Set (Fin N)), p))
      (fun x => ((x.1.interviewed x.2 s).ncard : ℝ) / N) (integrable_of_finite' _)).symm
  · filter_upwards [eventually_isProbabilityMeasure k, eventually_gt_atTop k] with N hN hk
    obtain ⟨C, hC⟩ := (Set.finite_range fun x : Population (Fin N) k × Set (Fin N) =>
      |((x.1.interviewed x.2 s).ncard : ℝ) / N|).bddAbove
    refine variance_prod_le .of_discrete (fun x => hC ⟨x, rfl⟩) (fun P => ?_) ?_
    · refine variance_setBernoulli_le fun j S S' h => ?_
      simpa using abs_interviewed_sub_le' (P := P) h s
    · refine variance_randomChoices_le hk fun j P P' h => ?_
      rw [← integral_sub (integrable_of_finite' _) (integrable_of_finite' _)]
      have := norm_integral_le_of_norm_le_const (μ := setBer((Set.univ : Set (Fin N)), p))
        (f := fun S => ((P.interviewed S s).ncard : ℝ) / N - ((P'.interviewed S s).ncard : ℝ) / N)
        (C := 2 * (1 + geomSum s k) / N)
        (.of_forall fun S => by simpa using abs_interviewed_sub_le h s S)
      rwa [probReal_univ, mul_one] at this

/-- **Section 5** (`s5:Is-1-2`). For `s = 1` the proportion interviewed converges to
`1 - (1 - p) ∑_i (1 - p) ^ i k ^ i e ^ (-k) / i! = 1 - (1 - p) e ^ (-k p)`; for `s = 2`, to
`1 - (1 - p) ∑_{i₁, i₂} (1 - p) ^ (i₁ + i₂) [e ^ (-k (1 + i₁)) k ^ i₁ (k i₁) ^ i₂ / (i₁! i₂!)]
= 1 - (1 - p) exp (-k [1 - (1 - p) e ^ (-p k)])`. -/
theorem limitProportion_one_two (k : ℕ) (p : I) :
    limitProportion k p 1 =
        1 - (1 - p) * ∑' i : ℕ, (1 - (p : ℝ)) ^ i * ((k : ℝ) ^ i * Real.exp (-k) / i !) ∧
      limitProportion k p 1 = 1 - (1 - p) * Real.exp (-(k * p)) ∧
      limitProportion k p 2 =
        1 - (1 - p) * ∑' i : ℕ × ℕ, (1 - (p : ℝ)) ^ (i.1 + i.2) *
          (Real.exp (-(k * (1 + i.1))) * (k : ℝ) ^ i.1 * ((k : ℝ) * i.1) ^ i.2 / (i.1 ! * i.2 !)) ∧
      limitProportion k p 2 =
        1 - (1 - p) * Real.exp (-(k * (1 - (1 - p) * Real.exp (-(p * k))))) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [(limitProportion_eq_tsum k 1 p).2, ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    simp [PrkLimit]
  · rw [(limitProportion_eq_tsum k 2 p).2, ← (finTwoArrowEquiv ℕ).symm.tsum_eq]
    congr 2
    refine tsum_congr fun i => ?_
    rw [PrkLimit_eq]
    simp [Fin.prod_univ_two]
  · simp only [limitProportion]
    rw [mul_comm (k : ℝ) (p : ℝ)]

/-- **Section 5** (`s5:Is-bound`). `I_s ≤ 1 - (1 - p) ^ (c_{sk} + 1)`, from Theorem 3: this bounds the
expected proportion interviewed in every finite population, and the proportion converges in probability
to `I_s`. -/
theorem limitProportion_le_of_theorem3 (k s : ℕ) (p : I) :
    limitProportion k p s ≤ 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
  have hB : 0 ≤ 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) :=
    sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 p.2.2) (by linarith [p.2.1]))
  refine le_of_forall_pos_le_add fun ε hε => sub_le_iff_le_add.1 ?_
  rcases le_or_gt (limitProportion k p s - ε) 0 with h0 | h0
  · exact h0.trans hB
  have hlim := ((proportion_interviewed_tendsto k s p hε).const_sub 1).const_mul
    (limitProportion k p s - ε)
  rw [sub_zero, mul_one] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_isProbabilityMeasure k, eventually_gt_atTop 0] with N hN hN0
  set μ := (randomChoices (Fin N) k).prod setBer((Set.univ : Set (Fin N)), p)
  set X : Population (Fin N) k × Set (Fin N) → ℝ := fun x => ((x.1.interviewed x.2 s).ncard : ℝ) / N
  -- The expected proportion is at most the bound of Theorem 3.
  have h1 : ∫ x, X x ∂μ ≤ 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
    refine (integral_prod _ (integrable_of_finite' _)).trans_le ?_
    have h (P : Population (Fin N) k) : ∫ S, X (P, S) ∂setBer(Set.univ, p) ≤
        1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
      rw [integral_div, div_le_iff₀ (by exact_mod_cast hN0), mul_comm]
      simpa using integral_interviewed_le (p := p) P s
    simpa using integral_mono (μ := randomChoices (Fin N) k) (integrable_of_finite' _)
      (integrable_const _) h
  -- The proportion is larger than `I_s - ε` with a probability close to one.
  have h2 : 1 - μ.real {x | ε ≤ |X x - limitProportion k p s|} ≤
      μ.real {x | limitProportion k p s - ε ≤ X x} := by
    rw [← probReal_compl_eq_one_sub .of_discrete]
    refine measureReal_mono fun x hx => ?_
    have hx' : |X x - limitProportion k p s| < ε := not_le.1 hx
    have := (abs_lt.1 hx').1
    change limitProportion k p s - ε ≤ X x
    linarith
  calc _ ≤ (limitProportion k p s - ε) * μ.real {x | limitProportion k p s - ε ≤ X x} :=
        mul_le_mul_of_nonneg_left h2 h0.le
    _ ≤ ∫ x, X x ∂μ := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun x => by positivity) (integrable_of_finite' _) _
    _ ≤ _ := h1

/-- **Section 5** (`s5:Is-induction`). `I_s ≤ 1 - (1 - p) ^ (c_{sk} + 1)`, by induction on `s`. -/
theorem limitProportion_le (k s : ℕ) (p : I) :
    limitProportion k p s ≤ 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
  have hq : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  induction s with
  | zero => simp [limitProportion, geomSum]
  | succ s ih =>
    have hc : geomSum (s + 1) k + 1 = (geomSum s k + 1) * k + 1 := by rw [geomSum_succ', mul_comm]
    have h1 : (1 - (p : ℝ)) ^ (geomSum s k + 1) ≤ Real.exp (-limitProportion k p s) := by
      have := Real.add_one_le_exp (-limitProportion k p s)
      linarith
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) hq
    rw [← Real.exp_natCast_mul, mul_neg, ← pow_mul, ← pow_succ', ← hc] at h2
    rw [limitProportion]
    linarith

end Goodman1961
