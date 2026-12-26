module

public import Goodman1961.RandomChoices.Influence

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
  sorry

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
  sorry

/-- **Section 5** (`s5:Pr-limit`). As `N → ∞`, `Pr_k{i₁, …, i_s}` approaches `Pr_k^∞{i₁, …, i_s}`. For `s = 1`,
the number of individuals who name an individual drawn at random has in the limit a Poisson distribution
with mean `k`. -/
theorem tendsto_Prk (k s : ℕ) (m : Fin s → ℕ) :
    Tendsto (fun N : ℕ => Prk N k s m) atTop (𝓝 (PrkLimit k s m)) := by
  sorry

/-- **Section 5** (`s5:conv-b`). `b_k(i₁, …, i_s)` converges in probability to `Pr_k^∞{i₁, …, i_s}`. -/
theorem profileProportion_tendsto (k s : ℕ) (m : Fin s → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (randomChoices (Fin N) k).real
      {P | ε ≤ |P.profileProportion s m - PrkLimit k s m|}) atTop (𝓝 0) := by
  sorry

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
  sorry

/-- **Section 5** (`s5:Is-sum`). The limit of the proportion interviewed is
`1 - (1 - p) ∑ (1 - p) ^ (i₁ + ⋯ + i_s) Pr_k^∞{i₁, …, i_s}`, where the sum is over all `i₁, …, i_s`, and it is
given by the recursion for `I_s`. -/
theorem limitProportion_eq_tsum (k s : ℕ) (p : I) :
    Summable (fun m : Fin s → ℕ => (1 - (p : ℝ)) ^ (∑ t, m t) * PrkLimit k s m) ∧
      limitProportion k p s =
        1 - (1 - p) * ∑' m : Fin s → ℕ, (1 - (p : ℝ)) ^ (∑ t, m t) * PrkLimit k s m := by
  sorry

/-- **Section 5** (`s5:conv-prop`). The proportion of the population interviewed in an `s` stage `k` name
snowball sample converges in probability to `I_s`, when the choices are random and the initial sample is
binomial and independent of them. -/
theorem proportion_interviewed_tendsto (k s : ℕ) (p : I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => ((randomChoices (Fin N) k).prod setBer((Set.univ : Set (Fin N)), p)).real
      {x | ε ≤ |((x.1.interviewed x.2 s).ncard : ℝ) / N - limitProportion k p s|}) atTop (𝓝 0) := by
  sorry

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
  sorry

/-- **Section 5** (`s5:Is-bound`). `I_s ≤ 1 - (1 - p) ^ (c_{sk} + 1)`, from Theorem 3: the proportion
interviewed in each finite population has this bound. -/
theorem limitProportion_le_of_theorem3 (k s : ℕ) (p : I) :
    limitProportion k p s ≤ 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
  sorry

/-- **Section 5** (`s5:Is-induction`). `I_s ≤ 1 - (1 - p) ^ (c_{sk} + 1)`, by induction on `s`. -/
theorem limitProportion_le (k s : ℕ) (p : I) :
    limitProportion k p s ≤ 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
  sorry

end Goodman1961
