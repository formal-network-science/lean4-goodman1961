module

public import Goodman1961.General.Estimators
public import Goodman1961.General.Interviewed

/-!
# Section 4: comparison of samples of `s` and of `s - 1` stages

An `s` stage sample with sampling fraction `p` is compared with an `s - 1` stage sample whose
sampling fraction `p'` gives the same maximum expected proportion of the population interviewed:
`(1 - p') ^ (c_{s-1,k} + 1) = (1 - p) ^ (c_{sk} + 1)`. From the second sample, `M_{sk}` is estimated
with the relationships that have `k + 1` or more individuals in the initial sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p p' : I} (P : Population V k)

/-- The paper's `P_{s-1,k} = ∑_{i=0}^{k} C(s + k, i) p' ^ i (1 - p') ^ (s + k - i)`, where
`p' = p_{s-1,k}`: the probability that at most `k` of the `s + k` individuals of a relationship are
in the sample. -/
noncomputable def missProb (s k : ℕ) (p' : I) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((s + k).choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (s + k - i)

/-- The paper's exponent `g_{sk} = (s + k) (c_{s-1,k} + 1) / (c_{sk} + 1)`. -/
noncomputable def compExponent (s k : ℕ) : ℝ :=
  (s + k : ℕ) * ((geomSum (s - 1) k : ℝ) + 1) / ((geomSum s k : ℝ) + 1)

/-- The probability that `k + 1` individuals or more of `s + k` are in the sample is
`1 - P_{s-1,k}`. -/
lemma tailProb_eq_one_sub_missProb (hs : 1 ≤ s) :
    tailProb (s + k) (k + 1) p' = 1 - missProb s k p' :=
  tailProb_eq_one_sub (by omega)

/-- `c_{sk} + 1 = 1 + k (c_{s-1,k} + 1)`. -/
lemma geomSum_add_one (hs : 1 ≤ s) (k : ℕ) :
    geomSum s k + 1 = 1 + k * (geomSum (s - 1) k + 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel]
  have h (n : ℕ) : geomSum (n + 1) k = geomSum n k + k ^ (n + 1) := by
    unfold geomSum; exact Finset.sum_Icc_succ_top (by omega) _
  induction s with
  | zero => simp [geomSum, add_comm]
  | succ s ih =>
    have ih := ih (by omega)
    rw [h s] at ih
    rw [h (s + 1), h s]
    linear_combination ih

/-- A natural power as a real power of another power. -/
lemma pow_eq_pow_rpow {q : ℝ} (hq : 0 ≤ q) (n b : ℕ) :
    q ^ n = (q ^ (b + 1)) ^ ((n : ℝ) / ((b : ℝ) + 1)) := by
  have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
  rw [← Real.rpow_natCast q (b + 1), ← Real.rpow_mul hq, Nat.cast_add_one, mul_div_cancel₀ _ hb,
    Real.rpow_natCast]

/-- **Section 4** (`s4:fraction`). The sampling fraction of the `s - 1` stage sample with the
maximum expected proportion `f` is `p' = 1 - (1 - f) ^ (1 / (c_{s-1,k} + 1))`. Both samples have the
maximum expected proportion `f` exactly when `(1 - p') ^ (c_{s-1,k} + 1) = (1 - p) ^ (c_{sk} + 1)`.
-/
theorem fraction_iff {f : ℝ} (hf : f = 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1)) :
    ((p' : ℝ) = 1 - (1 - f) ^ (1 / ((geomSum (s - 1) k : ℝ) + 1))) ↔
      (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  have hq' : 0 ≤ 1 - (p' : ℝ) := sub_nonneg.2 p'.2.2
  have h1 : 1 - f = (1 - (p : ℝ)) ^ (geomSum s k + 1) := by rw [hf]; ring
  have h2 := pow_eq_pow_rpow hq' 1 (geomSum (s - 1) k)
  rw [pow_one, Nat.cast_one] at h2
  rw [h1]
  constructor
  · intro h
    have h3 : 1 - (p' : ℝ) = ((1 - (p : ℝ)) ^ (geomSum s k + 1)) ^
        (1 / ((geomSum (s - 1) k : ℝ) + 1)) := by rw [h]; ring
    rw [h3, ← Real.rpow_mul_natCast (pow_nonneg hq _), Nat.cast_add_one,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  · intro h
    rw [← h, ← h2]; ring

/-- **Section 4** (`s4:w`). In an `s - 1` stage sample with sampling fraction `p'`, the number
`w_{sk} = w_{s,k,k+1} + ⋯ + w_{s,k,s+k}` of observed relationships with `k + 1` or more individuals
in the sample has a binomial distribution with expected value `M_{sk} (1 - P_{s-1,k})`. -/
theorem hasLaw_w (hs : 1 ≤ s) :
    ∃ r : I, (r : ℝ) = 1 - missProb s k p' ∧
      HasLaw (P.observedAtLeast s (s + k) (s - 1) (k + 1)) Bin(P.numRelationships s (s + k), r)
        setBer(Set.univ, p') ∧
      ∫ S, (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) ∂setBer(Set.univ, p') =
        P.numRelationships s (s + k) * (1 - missProb s k p') := by
  have h := P.hasLaw_observedAtLeast (s := s) (g := s + k) (t := s - 1) (d := k + 1) p' (by omega)
    (.inr (by omega))
  refine ⟨⟨tailProb (s + k) (k + 1) p', tailProb_mem _ _ _⟩, tailProb_eq_one_sub_missProb hs, h, ?_⟩
  rw [Population.integral_natCast p' h, ← tailProb_eq_one_sub_missProb hs]

/-- **Section 4** (`s4:Mstar`). The estimator `M* = w_{sk} / (1 - P_{s-1,k})` of `M_{sk}` from an
`s - 1` stage sample is unbiased, with variance `M_{sk} P_{s-1,k} / (1 - P_{s-1,k})`. -/
theorem integral_variance_Mstar (hp : (0 : ℝ) < p') (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p')
        ∂setBer(Set.univ, p') = P.numRelationships s (s + k) ∧
      Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
          setBer(Set.univ, p')] =
        P.numRelationships s (s + k) * missProb s k p' / (1 - missProb s k p') := by
  obtain ⟨r, hr, hlaw, hE⟩ := hasLaw_w (p' := p') P hs
  have h0 : 0 < 1 - missProb s k p' := by
    rw [← tailProb_eq_one_sub_missProb hs]; exact tailProb_pos hp (by omega)
  have h := Population.variance_natCast p' hlaw
  refine ⟨by rw [integral_div, hE, mul_div_cancel_right₀ _ h0.ne'], ?_⟩
  simp_rw [div_eq_mul_inv _ (1 - missProb s k p')]
  rw [variance_mul_const, h, hr]
  field_simp
  ring

/-- **Section 4** (`s4:Mstar-mvu`). `M*` has minimum variance among the unbiased estimators of
`M_{sk}` based on `(w_{s,k,k+1}, …, w_{s,k,s+k})`, when the population characteristics are unknown.
-/
theorem variance_Mstar_le (hp : (0 : ℝ) < p') (hs : 1 ≤ s) (hk : 1 ≤ k)
    {f : (Finset.Icc (k + 1) (s + k) → ℕ) → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (fun j => Q.observed s (s + k) (s - 1) S j) ∂setBer(Set.univ, p') =
        Q.numRelationships s (s + k)) :
    Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
        setBer(Set.univ, p')] ≤
      Var[fun S => f (fun j => P.observed s (s + k) (s - 1) S j); setBer(Set.univ, p')] := by
  have h := variance_estimator_le_of_counts P (t := s - 1) (d := k + 1) hp hs hk (by omega)
    (by omega) (.inr (by omega)) hf
  rwa [tailProb_eq_one_sub_missProb hs] at h

/-- **Section 4** (`s4:exponents`). The variance of `M̂_{sk}` as a function of the common maximum
expected proportion `f`, with the exponent `e_{sk} = (s + k) / (c_{sk} + 1)`, and as a function of
the sampling fraction `p'` of the `s - 1` stage sample, with the exponent `g_{sk}`. -/
theorem variance_Mhat_eq_rpow (hp : (0 : ℝ) < p) (hs : 1 ≤ s) {f : ℝ}
    (hf : f = 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1))
    (h : (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1)) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - f) ^ ((s + k : ℕ) / ((geomSum s k : ℝ) + 1)) /
        (1 - (1 - f) ^ ((s + k : ℕ) / ((geomSum s k : ℝ) + 1))) ∧
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - (p' : ℝ)) ^ compExponent s k /
        (1 - (1 - (p' : ℝ)) ^ compExponent s k) := by
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  have hq' : 0 ≤ 1 - (p' : ℝ) := sub_nonneg.2 p'.2.2
  have h1 : 1 - f = (1 - (p : ℝ)) ^ (geomSum s k + 1) := by rw [hf]; ring
  have h2 := pow_eq_pow_rpow hq (s + k) (geomSum s k)
  have h3 : (1 - (p : ℝ)) ^ (s + k) = (1 - (p' : ℝ)) ^ compExponent s k := by
    rw [h2, ← h, ← Real.rpow_natCast_mul hq', Nat.cast_add_one]
    congr 1
    rw [compExponent]; ring
  rw [variance_Mhat P hp hs]
  exact ⟨by rw [h1, ← h2], by rw [h3]⟩

/-- **Section 4** (`s4:difference`). The difference of the variances of `M*` and `M̂`, in its two
forms. -/
theorem variance_Mstar_sub_variance_Mhat (hp : (0 : ℝ) < p) (hp' : (0 : ℝ) < p') (hs : 1 ≤ s)
    (h : (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1)) :
    Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
          setBer(Set.univ, p')] -
        Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
          setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (missProb s k p' / (1 - missProb s k p') -
        (1 - (p' : ℝ)) ^ compExponent s k / (1 - (1 - (p' : ℝ)) ^ compExponent s k)) ∧
    Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
          setBer(Set.univ, p')] -
        Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
          setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (missProb s k p' - (1 - (p' : ℝ)) ^ compExponent s k) /
        ((1 - missProb s k p') * (1 - (1 - (p' : ℝ)) ^ compExponent s k)) := by
  have h1 : 1 - missProb s k p' ≠ 0 := by
    rw [← tailProb_eq_one_sub_missProb hs]; exact (tailProb_pos hp' (by omega)).ne'
  have h2 : 1 - (1 - (p' : ℝ)) ^ compExponent s k ≠ 0 := by
    have h3 := (variance_Mhat_eq_rpow P hp hs rfl h).1
    have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
    have hq' : 0 ≤ 1 - (p' : ℝ) := sub_nonneg.2 p'.2.2
    have h4 : (1 - (p : ℝ)) ^ (s + k) = (1 - (p' : ℝ)) ^ compExponent s k := by
      rw [pow_eq_pow_rpow hq (s + k) (geomSum s k), ← h, ← Real.rpow_natCast_mul hq',
        Nat.cast_add_one]
      congr 1
      rw [compExponent]; ring
    rw [← h4, ← tailProb_one]
    exact (tailProb_pos hp (by omega)).ne'
  rw [(integral_variance_Mstar P hp' hs).2, (variance_Mhat_eq_rpow P hp hs rfl h).2]
  constructor
  · ring
  · field_simp
    ring

/-- **Section 4** (`s4:s1-inequality`). The inequality from which the paper derives the case
`s = 1`, where the sampling fraction `p'` of the sample without stages is less than one. -/
theorem one_stage_inequality (hk : 1 ≤ k) (hp0 : (0 : ℝ) < p') (hp1 : (p' : ℝ) < 1) :
    (∑ i ∈ Finset.range (k + 1), ((k + 1).choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k + 1 - i) -
          (1 - p')) / (1 - p') >
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k - i) - 1 ∧
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k - i) - 1 = 0 := by
  have hq : 0 < 1 - (p' : ℝ) := sub_pos.2 hp1
  have h0 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k - i) =
      1 := by
    calc _ = ((p' : ℝ) + (1 - p')) ^ k := by
          rw [add_pow]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := by simp
  refine ⟨?_, by rw [h0, sub_self]⟩
  rw [gt_iff_lt, lt_div_iff₀ hq, sub_mul, Finset.sum_mul, one_mul]
  refine sub_lt_sub_right (Finset.sum_lt_sum (fun i hi => ?_) ⟨k, by simp, ?_⟩) _
  · have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
    rw [show k + 1 - i = k - i + 1 by omega, pow_succ, mul_assoc _ _ (1 - (p' : ℝ))]
    have h1 : (k.choose i : ℝ) ≤ (k + 1).choose i := by
      exact_mod_cast Nat.choose_le_choose i (Nat.le_succ k)
    have h2 : 0 ≤ (p' : ℝ) ^ i := pow_nonneg p'.2.1 i
    gcongr
  · have h1 : (k.choose k : ℝ) < (k + 1).choose k := by
      rw [Nat.choose_self, Nat.choose_succ_self_right]
      push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : 0 < (p' : ℝ) ^ k := pow_pos hp0 k
    rw [show k + 1 - k = 1 by omega, Nat.sub_self, pow_zero, mul_one, pow_one]
    gcongr

/-- **Section 4** (`s4:s1`). For `s = 1`, a one stage sample is preferable to a sample without
stages for the estimation of the number of cliques of `k + 1` persons. -/
theorem variance_Mhat_lt_variance_Mstar_one (hk : 1 ≤ k) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (h : 1 - (p' : ℝ) = (1 - (p : ℝ)) ^ (k + 1)) (hM : 1 ≤ P.numRelationships 1 (1 + k)) :
    Var[fun S => (P.observedAtLeast 1 (1 + k) 1 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (1 + k));
        setBer(Set.univ, p)] <
      Var[fun S => (P.observedAtLeast 1 (1 + k) 0 (k + 1) S : ℝ) / (1 - missProb 1 k p');
        setBer(Set.univ, p')] := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.2 hp1
  have hp1' : (p' : ℝ) < 1 := by have := pow_pos hq (k + 1); linarith
  have hp0' : (0 : ℝ) < p' := by
    have := pow_lt_one₀ hq.le (by linarith) (show k + 1 ≠ 0 by omega); linarith
  have h1 : 1 - (p' : ℝ) < missProb 1 k p' := by
    obtain ⟨h2, h3⟩ := one_stage_inequality hk hp0' hp1'
    rw [h3, gt_iff_lt, lt_div_iff₀ (sub_pos.2 hp1'), zero_mul, sub_pos] at h2
    rwa [missProb, add_comm 1 k]
  have h2 : missProb 1 k p' < 1 := by
    have := tailProb_pos (g := 1 + k) (d := k + 1) hp0' (by omega)
    rw [tailProb_eq_one_sub_missProb le_rfl] at this
    linarith
  have hM' : (0 : ℝ) < P.numRelationships 1 (1 + k) := by exact_mod_cast hM
  -- For `s = 1` the exponent `g_{1k}` is one.
  have hg : compExponent 1 k = 1 := by
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    simp [compExponent, geomSum, add_comm (1 : ℝ), this]
  have h4 := (variance_Mstar_sub_variance_Mhat P hp0 hp0' le_rfl (by simpa [geomSum] using h)).2
  rw [Nat.sub_self, hg, Real.rpow_one, sub_sub_cancel] at h4
  rw [← sub_pos, h4]
  have h5 : 0 < 1 - missProb 1 k p' := sub_pos.2 h2
  have h6 : 0 < missProb 1 k p' - (1 - (p' : ℝ)) := sub_pos.2 h1
  positivity

/-- **Section 4** (`s4:negative`). It is not always the case that an `s` stage sample is preferable
to a comparable `s - 1` stage sample, except when `k = 1` or `s = 1`: for all `s ≥ 2` and `k ≥ 2`,
the difference of the variances is negative when `p_{s-1,k}` is close enough to one. The paper gives
the example `s = k = 2`. -/
theorem variance_Mstar_lt_variance_Mhat (hs : 2 ≤ s) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p p' : I, (p : ℝ) < 1 → 1 - δ < (p' : ℝ) →
      (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1) →
      ∀ (N : ℕ) (Q : Population (Fin N) k), 1 ≤ Q.numRelationships s (s + k) →
        Var[fun S => (Q.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
            setBer(Set.univ, p')] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] := by
  set g := compExponent s k with hg
  have hgs : g < s := by
    have h1 : ((geomSum s k : ℝ) + 1) = 1 + k * ((geomSum (s - 1) k : ℝ) + 1) := by
      exact_mod_cast geomSum_add_one (by omega : 1 ≤ s) k
    have h2 : (0 : ℝ) < (geomSum s k : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) ≤ (geomSum (s - 1) k : ℝ) + 1 := by positivity
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (s : ℝ) + k ≤ s * k := by nlinarith
    rw [hg, compExponent, div_lt_iff₀ h2, h1]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h4 h3]
  have hsg : 0 < (s : ℝ) - g := sub_pos.2 hgs
  set C : ℝ := ∑ i ∈ Finset.range (k + 1), ((s + k).choose i : ℝ) with hC
  have hC0 : 0 < C := by
    refine lt_of_lt_of_le one_pos ?_
    have := Finset.single_le_sum (f := fun i => ((s + k).choose i : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.2 (Nat.succ_pos k))
    simpa using this
  refine ⟨C⁻¹ ^ (1 / ((s : ℝ) - g)), Real.rpow_pos_of_pos (inv_pos.2 hC0) _, ?_⟩
  intro p p' hp1 hp' h N Q hM
  set ε : ℝ := 1 - p' with hε
  have hs1 : 1 ≤ s := by omega
  have hε0 : 0 < ε := by
    have h1 : 0 < ε ^ (geomSum (s - 1) k + 1) := by rw [h]; exact pow_pos (sub_pos.2 hp1) _
    exact lt_of_le_of_ne (sub_nonneg.2 p'.2.2) fun h0 => by
      rw [← h0, zero_pow (by omega)] at h1; exact lt_irrefl _ h1
  have hε1 : ε ≤ 1 := by have := p'.2.1; linarith
  have hεlt : ε < C⁻¹ ^ (1 / ((s : ℝ) - g)) := by linarith
  have h1 : C * ε ^ ((s : ℝ) - g) < 1 := by
    have h2 : ε ^ ((s : ℝ) - g) < C⁻¹ := by
      have := Real.rpow_lt_rpow hε0.le hεlt hsg
      rwa [← Real.rpow_mul (inv_pos.2 hC0).le, one_div_mul_cancel hsg.ne', Real.rpow_one] at this
    calc _ < C * C⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC0.ne'
  have h2 : missProb s k p' ≤ C * ε ^ s := by
    rw [missProb, hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
    have h3 : (p' : ℝ) ^ i ≤ 1 := pow_le_one₀ p'.2.1 p'.2.2
    have h4 : ε ^ (s + k - i) ≤ ε ^ s := pow_le_pow_of_le_one hε0.le hε1 (by omega)
    calc ((s + k).choose i : ℝ) * (p' : ℝ) ^ i * ε ^ (s + k - i)
        ≤ ((s + k).choose i : ℝ) * 1 * ε ^ s := by gcongr
      _ = _ := by ring
  have h3 : missProb s k p' < ε ^ g := by
    refine lt_of_le_of_lt h2 ?_
    have h4 : ε ^ s = ε ^ ((s : ℝ) - g) * ε ^ g := by
      rw [← Real.rpow_add hε0, sub_add_cancel, Real.rpow_natCast]
    have h5 : 0 < ε ^ g := Real.rpow_pos_of_pos hε0 g
    rw [h4, ← mul_assoc]
    calc _ < 1 * ε ^ g := by gcongr
      _ = _ := one_mul _
  have hp0' : (0 : ℝ) < p' := by
    refine lt_of_le_of_ne p'.2.1 fun h0 => ?_
    have h5 : ε = 1 := by rw [hε, ← h0, sub_zero]
    rw [h5, Real.one_rpow, mul_one] at h1
    have h6 : (1 : ℝ) ≤ C := by
      have := Finset.single_le_sum (f := fun i => ((s + k).choose i : ℝ)) (fun i _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos k))
      simpa using this
    linarith
  have hp0 : (0 : ℝ) < p := by
    refine lt_of_le_of_ne p.2.1 fun h0 => ?_
    rw [← h0, sub_zero, one_pow] at h
    have := pow_lt_one₀ hε0.le (by linarith : ε < 1) (show geomSum (s - 1) k + 1 ≠ 0 by omega)
    linarith
  have h7 : ε ^ g < 1 := by
    have hg0 : 0 < g := by rw [hg, compExponent]; positivity
    exact Real.rpow_lt_one hε0.le (by linarith) hg0
  have hM' : (0 : ℝ) < Q.numRelationships s (s + k) := by exact_mod_cast hM
  rw [← sub_neg, (variance_Mstar_sub_variance_Mhat Q hp0 hp0' hs1 h).2]
  have h8 : 0 < 1 - ε ^ g := sub_pos.2 h7
  have h9 : 0 < 1 - missProb s k p' := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hM' (sub_neg.2 h3)) (mul_pos h9 h8)

end Goodman1961
