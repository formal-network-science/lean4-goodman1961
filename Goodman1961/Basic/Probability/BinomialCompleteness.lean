module

public import Mathlib.Probability.Distributions.Binomial

/-!
# Completeness of the binomial family with a fixed probability and an unknown number of trials

If the expectation of `f(X)` vanishes for `X` of law `Bin(n, r)` for every `n`, with `0 < r` fixed,
then `f = 0` (`eq_zero_of_forall_integral_binomial_eq_zero`): the equations determine `f 0`, `f 1`,
`f 2`, … one after the other. When the equation for `n = 0` is missing, the solutions are the
multiples of `x ↦ (-(1 - r) / r) ^ x` (`eq_mul_pow_of_forall_integral_binomial_eq_zero`).
-/

@[expose] public section

open MeasureTheory unitInterval

namespace ProbabilityTheory

variable {r : I} {f : ℕ → ℝ}

/-- The expectation of `c ^ X` for `X` of law `Bin(n, r)`. -/
lemma integral_pow_binomial (n : ℕ) (r : I) (c : ℝ) :
    ∫ x, c ^ x ∂Bin(n, r) = (r * c + (1 - r)) ^ n := by
  rw [integral_binomial, add_pow, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, mul_pow]; ring

/-- The expectation of `X c ^ X` for `X` of law `Bin(n + 1, r)`. -/
lemma integral_mul_pow_binomial (n : ℕ) (r : I) (c : ℝ) :
    ∫ x, (x : ℝ) * c ^ x ∂Bin(n + 1, r) = (n + 1) * (r * c) * (r * c + (1 - r)) ^ n := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ', add_pow, Finset.mul_sum]
  simp only [smul_eq_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_add_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ((n + 1).choose (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ) = (n + 1) * n.choose x := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n x).symm
  calc _ = ((n + 1).choose (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ) *
        ((r : ℝ) ^ (x + 1) * (1 - r) ^ (n - x) * c ^ (x + 1)) := by ring
    _ = _ := by rw [h]; ring

/-- The expectation of `C(X, i) c ^ (X - i)` for `X` of law `Bin(n, r)`. -/
lemma integral_choose_mul_pow_binomial (n i : ℕ) (r : I) (c : ℝ) :
    ∫ x, (x.choose i : ℝ) * c ^ (x - i) ∂Bin(n, r) =
      n.choose i * (r : ℝ) ^ i * (r * c + (1 - r)) ^ (n - i) := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  simp only [smul_eq_mul]
  by_cases hi : i ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Nat.choose_eq_zero_of_lt (n := x) (by have := Finset.mem_range.1 hx; omega)]; simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + m + 1 = i + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero fun x hx => by
      rw [Nat.choose_eq_zero_of_lt (n := x) (Finset.mem_range.1 hx)]; simp, zero_add,
    Nat.add_sub_cancel_left, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h : ((i + m).choose (i + y) : ℝ) * (i + y).choose i = (i + m).choose i * m.choose y := by
    have := Nat.choose_mul (n := i + m) (k := i + y) (s := i)
      (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  rw [Nat.add_sub_cancel_left, Nat.add_sub_add_left]
  calc _ = (((i + m).choose (i + y) : ℝ) * (i + y).choose i) *
        ((r : ℝ) ^ (i + y) * (1 - r) ^ (m - y) * c ^ y) := by ring
    _ = _ := by rw [h]; ring

/-- For `0 < r`, the function `x ↦ C(x, i) r^{-i} (-(1 - r) / r) ^ (x - i)` has the expectation `1`
under `Bin(i, r)` and `0` under `Bin(n, r)` for every `n ≠ i`: it is an unbiased estimator of the
indicator of `n = i`. -/
theorem integral_indicator_estimator (hr : (0 : ℝ) < r) (n i : ℕ) :
    ∫ x, (x.choose i : ℝ) * (-(1 - r) / r) ^ (x - i) / (r : ℝ) ^ i ∂Bin(n, r) =
      if n = i then 1 else 0 := by
  rw [integral_div, integral_choose_mul_pow_binomial, mul_div_cancel₀ _ hr.ne', neg_add_cancel]
  rcases lt_trichotomy n i with h | rfl | h
  · rw [Nat.choose_eq_zero_of_lt h, ite_eq_right h.ne]; simp
  · simp [hr.ne']
  · rw [zero_pow (by omega), ite_eq_right h.ne']; simp

/-- A function whose expectation vanishes under `Bin(n, r)` for every `n` is zero, if `0 < r`. -/
theorem eq_zero_of_forall_integral_binomial_eq_zero (hr : (0 : ℝ) < r)
    (h : ∀ n : ℕ, ∫ x, f x ∂Bin(n, r) = 0) : f = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := h n
    rw [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ,
      Finset.sum_eq_zero fun x hx => by rw [ih x (Finset.mem_range.1 hx)]; simp, zero_add] at this
    simpa [hr.ne'] using this

/-- A function whose expectation vanishes under `Bin(n, r)` for every `n ≥ 1` is a multiple of
`x ↦ (-(1 - r) / r) ^ x`, if `0 < r`. -/
theorem eq_mul_pow_of_forall_integral_binomial_eq_zero (hr : (0 : ℝ) < r)
    (h : ∀ n : ℕ, 1 ≤ n → ∫ x, f x ∂Bin(n, r) = 0) (x : ℕ) :
    f x = f 0 * (-(1 - r) / r) ^ x := by
  have key := eq_zero_of_forall_integral_binomial_eq_zero (f := fun x => f x - f 0 *
    (-(1 - r) / r) ^ x) hr fun n => by
      rw [integral_sub (integrable_binomial _) (integrable_binomial _), integral_const_mul,
        integral_pow_binomial, mul_div_cancel₀ _ hr.ne']
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [integral_binomial]
      · rw [h n hn, neg_add_cancel, zero_pow hn.ne']; simp
  exact sub_eq_zero.1 (congrFun key x)

end ProbabilityTheory
