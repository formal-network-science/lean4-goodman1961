module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

/-!
# Bounds for the variance of functions of independent variables

* `variance_pi_le`: the Efron–Stein inequality, in its form for bounded differences.
* `tendsto_measureReal_abs_sub_ge`: Chebyshev's inequality for a sequence of variables, each on a
  probability space of its own.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-- If the conditional variances on the second factor of a product are at most `A`, and the variance
of the conditional mean is at most `B`, the variance is at most `A + B`. -/
lemma variance_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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
lemma variance_pi_le {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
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
lemma tendsto_measureReal_abs_sub_ge {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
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

end ProbabilityTheory
