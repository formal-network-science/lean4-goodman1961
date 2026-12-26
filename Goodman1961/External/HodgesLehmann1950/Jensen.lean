module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hodges and Lehmann (1950): the expectation of a convex function

J. L. Hodges, Jr. and E. L. Lehmann, *Some problems in minimax point estimation*, Ann. Math.
Statist. 21 (1950), 182–197.

The paper cites p. 186 of this work for a consequence of the convexity of `-log x`: that the
logarithm of a mean is at least the mean of the logarithms. This is the inequality
`φ(E X) ≤ E φ(X)` for the convex function `φ(x) = -log x`, stated here for any convex function and
for a random variable with finitely many values, as the paper uses it.
-/

@[expose] public section

namespace External.HodgesLehmann1950

variable {ι : Type*} {t : Finset ι} {b x : ι → ℝ}

/-- **Jensen's inequality** (`hodgesLehmann1950:convex`). The value of a convex function at
the mean of a finite distribution, with the probabilities `b i` and the values `x i`, is at most the
mean of its values. The proof is Mathlib's proof of Jensen's inequality, by induction on the number
of values. -/
theorem map_mean_le_mean_map {D : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ D φ)
    (hb : ∀ i ∈ t, 0 ≤ b i) (h1 : ∑ i ∈ t, b i = 1) (hx : ∀ i ∈ t, x i ∈ D) :
    φ (∑ i ∈ t, b i * x i) ≤ ∑ i ∈ t, b i * φ (x i) := by
  simpa only [smul_eq_mul] using hφ.map_sum_le hb h1 hx

/-- **Hodges and Lehmann, p. 186**, as cited (`hodgesLehmann1950:convex`). The case `φ(x) = -log x`:
the mean of the logarithms is at most the logarithm of the mean. -/
theorem mean_log_le_log_mean (hb : ∀ i ∈ t, 0 ≤ b i) (h1 : ∑ i ∈ t, b i = 1)
    (hx : ∀ i ∈ t, 0 < x i) : ∑ i ∈ t, b i * Real.log (x i) ≤ Real.log (∑ i ∈ t, b i * x i) := by
  have h := map_mean_le_mean_map (φ := -Real.log) strictConcaveOn_log_Ioi.concaveOn.neg hb h1 hx
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
  linarith

end External.HodgesLehmann1950
