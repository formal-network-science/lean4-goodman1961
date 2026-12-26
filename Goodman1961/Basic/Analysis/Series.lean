module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sums of nonnegative terms, and the Poisson series

* `eventually_lt_sum`: Fatou's lemma for sums.
* `hasSum_snoc`: a sum over tuples, by the last coordinate first.
* `hasSum_pow_poisson`, `hasSum_mul_poisson`: the generating function and the mean of the Poisson
  distribution, as series.
-/

@[expose] public section

open Filter Topology
open scoped Nat

/-- Fatou's lemma for sums of nonnegative terms that converge one by one. -/
lemma eventually_lt_sum {ι : Type*} {S : ℕ → Finset ι} (hS : ∀ i, ∀ᶠ N in atTop, i ∈ S N)
    {b : ℕ → ι → ℝ} {b' : ι → ℝ} {B : ℝ} (h0 : ∀ᶠ N in atTop, ∀ i, 0 ≤ b N i)
    (hb : ∀ i, Tendsto (fun N => b N i) atTop (𝓝 (b' i))) (hB : HasSum b' B) {B' : ℝ}
    (hB' : B' < B) : ∀ᶠ N in atTop, B' < ∑ i ∈ S N, b N i := by
  obtain ⟨F, hF⟩ := ((hB.eventually (lt_mem_nhds hB'))).exists
  have h1 : ∀ᶠ N in atTop, B' < ∑ i ∈ F, b N i :=
    (tendsto_finsetSum F fun i _ => hb i).eventually (lt_mem_nhds hF)
  have h2 : ∀ᶠ N in atTop, F ⊆ S N := (Filter.eventually_all_finset F).2 fun i _ => hS i
  filter_upwards [h0, h1, h2] with N h0 h1 h2
  exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg h2 fun i _ _ => h0 i)

/-- Summation over the last coordinate first, for a function with nonnegative values. -/
lemma hasSum_snoc {s : ℕ} {f : (Fin (s + 1) → ℕ) → ℝ} (h0 : ∀ m, 0 ≤ f m) {F : (Fin s → ℕ) → ℝ}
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
lemma hasSum_pow_poisson (r w : ℝ) :
    HasSum (fun i : ℕ => w ^ i * (r ^ i * Real.exp (-r) / i !)) (Real.exp (-(r * (1 - w)))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r * w)).mul_right (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · ext i; rw [mul_pow]; ring
  · congr 1; ring

/-- The mean of the Poisson distribution. -/
lemma hasSum_mul_poisson (r : ℝ) :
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
