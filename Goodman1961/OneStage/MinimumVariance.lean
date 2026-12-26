module

public import Goodman1961.OneStage.Counts

/-!
# Section 2: Theorem 1

One stage and one name. The estimator `M̂₁₁ = x₁₁ / (p (2 - p))` and the simplified set of data
`(w₁₁₁, w₁₁₂, z₁₁)`: its joint law, the sufficiency of `(x₁₁, z₁₁)`, the uniqueness of the unbiased
estimator based on `x₁₁`, and the minimum variance of `M̂₁₁`.

The paper's Theorem 1 makes no exception. Its proof uses that `(M₁₁, T₁₁)` ranges through a
Cartesian product, and with this premise the theorem holds (`theorem1_cartesian`). But no population
has no mutual relationship and exactly one or two individuals, so `(0, 1)` and `(0, 2)` are not
values of `(M₁₁, T₁₁)`, and the theorem fails at the populations with one mutual relationship and
one or two other individuals (`theorem1_counterexample`). It holds at all the others (`theorem1`).
The population without individuals counts as a population here. If it is excluded, `(0, 0)` is not a
value of `(M₁₁, T₁₁)` either, and the theorem fails also at the populations that consist of two
individuals who would name each other (`theorem1_counterexample_of_nonempty`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

/-- **Section 2** (`s2:n`). With `y + z₁₁ = n`, the size of the sample:
`E n = N p = E y + E z₁₁ = 2 M₁₁ p + T₁₁ p`. -/
theorem integral_sample_size :
    (∀ S : Set V, P.y S + P.sampledOutside 1 2 S = S.ncard) ∧
      ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) = Fintype.card V * p ∧
      ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) =
        ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) +
          ∫ S, (P.sampledOutside 1 2 S : ℝ) ∂setBer(Set.univ, p) ∧
      ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) +
        ∫ S, (P.sampledOutside 1 2 S : ℝ) ∂setBer(Set.univ, p) =
        2 * P.numRelationships 1 2 * p + P.numOutside 1 2 * p := by
  have h1 (S : Set V) : P.y S + P.sampledOutside 1 2 S = S.ncard := by
    have h : {i ∈ S | ∀ A ∈ P.relationships 1 2, i ∉ A} =
        S \ {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; push Not; tauto
    rw [Population.y, Population.sampledOutside, h, add_comm]
    exact Set.ncard_sdiff_add_ncard_of_subset (Set.sep_subset _ _)
  have h2 : ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) = Fintype.card V * p := by
    have h := hasLaw_ncard_inter (Finset.univ : Finset V) p
    simp only [Finset.coe_univ, Set.univ_inter, Finset.card_univ] at h
    exact Population.integral_natCast p h
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← integral_add (integrable_of_finite' _) (integrable_of_finite' _)]
    simp_rw [← h1]; push_cast; rfl
  · rw [(hasLaw_y P).2.1, Population.integral_natCast p (P.hasLaw_sampledOutside p)]

private lemma measureReal_inter_eq_mul {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β] {μ : Measure Ω}
    {X : Ω → α} {Y : Ω → β} (h : IndepFun X Y μ) (s : Set α) (t : Set β) :
    μ.real (X ⁻¹' s ∩ Y ⁻¹' t) = μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' t) := by
  rw [measureReal_def, indepFun_iff_measure_inter_preimage_eq_mul.1 h s t .of_discrete .of_discrete,
    ENNReal.toReal_mul]
  rfl

/-- **Section 2** (`s2:joint`). The joint distribution of `w₁₁₁, w₁₁₂, z₁₁` is the product of a
trinomial and a binomial distribution. -/
theorem joint_distribution (a b c : ℕ) (hab : a + b ≤ P.numRelationships 1 2) :
    setBer(Set.univ, p).real
        {S | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c} =
      ((p : ℝ) ^ 2) ^ b * (2 * p * (1 - p)) ^ a *
        ((1 - (p : ℝ)) ^ 2) ^ (P.numRelationships 1 2 - (a + b)) * (p : ℝ) ^ c *
        (1 - (p : ℝ)) ^ (P.numOutside 1 2 - c) *
        (((P.numRelationships 1 2)! : ℝ) / (a ! * b ! * (P.numRelationships 1 2 - (a + b))!) *
          (P.numOutside 1 2).choose c) := by
  have hind := P.indepFun_observed_sampledOutside (s := 1) (g := 2) (t := 1) (d := 1) p le_rfl
    (Or.inl le_rfl)
  have h1 : {S : Set V | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧
      P.sampledOutside 1 2 S = c} =
      (fun S (j : Finset.Icc 1 2) => P.observed 1 2 1 S j) ⁻¹'
        {w | w ⟨1, by simp⟩ = a ∧ w ⟨2, by simp⟩ = b} ∩ P.sampledOutside 1 2 ⁻¹' {c} := by
    ext S; simp [and_assoc]
  have h2 : (fun S (j : Finset.Icc 1 2) => P.observed 1 2 1 S j) ⁻¹'
      {w | w ⟨1, by simp⟩ = a ∧ w ⟨2, by simp⟩ = b} = {S | P.y₂ S = 2 * b ∧ P.y₁ S = a} := by
    ext S
    have := counts P S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this.2.1, this.2.2.1]
    omega
  rw [h1, measureReal_inter_eq_mul hind, h2,
    trinomial P b a (by omega)]
  have h3 := (P.hasLaw_sampledOutside (s := 1) (g := 2) p).measureReal_eq
      (p := fun z => z = c) .of_discrete
  have h4 : setBer(Set.univ, p).real (P.sampledOutside 1 2 ⁻¹' {c}) =
      (P.numOutside 1 2).choose c * (p : ℝ) ^ c * (1 - p) ^ (P.numOutside 1 2 - c) :=
    h3.trans (binomial_real_singleton _ _ _)
  rw [h4, add_comm b a]
  ring

/-- **Section 2** (`s2:Pr-x`). The distribution of `x₁₁`. -/
theorem distribution_x₁₁ (a : ℕ) :
    setBer(Set.univ, p).real {S | P.observedAtLeast 1 2 1 1 S = a} =
      ((1 - (p : ℝ)) ^ 2) ^ (P.numRelationships 1 2 - a) * (1 - (1 - (p : ℝ)) ^ 2) ^ a *
        (P.numRelationships 1 2).choose a := by
  obtain ⟨r, hr, h⟩ := (hasLaw_x₁₁ (p := p) P).1
  have h1 := h.measureReal_eq (p := fun x => x = a) .of_discrete
  rw [h1, Set.ofPred_eq_eq_singleton, binomial_real_singleton, hr]
  ring

private lemma indepFun_x₁₁_z₁₁ :
    IndepFun (P.observedAtLeast 1 2 1 1) (P.sampledOutside 1 2) setBer(Set.univ, p) := by
  have hind := P.indepFun_observed_sampledOutside (s := 1) (g := 2) (t := 1) (d := 1) p le_rfl
    (Or.inl le_rfl)
  have h := hind.comp
      (Measurable.of_discrete (f := fun w : Finset.Icc 1 2 → ℕ => ∑ j, w j)) measurable_id
  have h1 : P.observedAtLeast 1 2 1 1 =
      (fun w : Finset.Icc 1 2 → ℕ => ∑ j, w j) ∘ fun S j => P.observed 1 2 1 S j :=
    funext fun S => (Population.total_simplified (P := P) S).symm
  rw [h1]
  exact h

private lemma measureReal_x₁₁_z₁₁ (a c : ℕ) : setBer(Set.univ, p).real
    {S | P.observedAtLeast 1 2 1 1 S = a ∧ P.sampledOutside 1 2 S = c} =
      setBer(Set.univ, p).real {S | P.observedAtLeast 1 2 1 1 S = a} *
        setBer(Set.univ, p).real {S | P.sampledOutside 1 2 S = c} :=
  measureReal_inter_eq_mul (indepFun_x₁₁_z₁₁ P) {a} {c}

private lemma measureReal_z₁₁ (c : ℕ) : setBer(Set.univ, p).real {S | P.sampledOutside 1 2 S = c} =
    (P.numOutside 1 2).choose c * (p : ℝ) ^ c * (1 - p) ^ (P.numOutside 1 2 - c) :=
  ((P.hasLaw_sampledOutside p).measureReal_eq (p := fun z => z = c) .of_discrete).trans
    (binomial_real_singleton _ _ _)

/-- **Section 2** (`s2:cond`). The conditional distribution of `(w₁₁₁, w₁₁₂, z₁₁)` given `x₁₁` and
`z₁₁` is `r ^ w₁₁₂ h ^ w₁₁₁ C(x₁₁, w₁₁₁)`, with `r = p / (2 - p)` and `h = 1 - r`. It depends
neither on `M₁₁` nor on `T₁₁`: `x₁₁` and `z₁₁` are jointly sufficient. -/
theorem conditional_distribution (hp : (0 : ℝ) < p) (a b c : ℕ)
    (h : setBer(Set.univ, p)
      {S | P.observedAtLeast 1 2 1 1 S = a + b ∧ P.sampledOutside 1 2 S = c} ≠
      0) :
    (ProbabilityTheory.cond setBer(Set.univ, p)
        {S | P.observedAtLeast 1 2 1 1 S = a + b ∧ P.sampledOutside 1 2 S = c}).real
      {S | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c} =
      ((p : ℝ) / (2 - p)) ^ b * (1 - (p : ℝ) / (2 - p)) ^ a * (a + b).choose a := by
  have hx := counts P
  set A := {S : Set V | P.observedAtLeast 1 2 1 1 S = a + b ∧ P.sampledOutside 1 2 S = c} with hA
  have hsub : A ∩
      {S | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c} =
      {S | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c} := by
    refine Set.inter_eq_right.2 fun S hS => ?_
    have h1 : P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c := hS
    exact ⟨by rw [(hx S).2.2.2]; omega, h1.2.2⟩
  have hA0 : setBer(Set.univ, p).real A ≠ 0 := fun h0 => h ((measureReal_eq_zero_iff).1 h0)
  have hAr := measureReal_x₁₁_z₁₁ (p := p) P (a + b) c
  rw [← hA, distribution_x₁₁, measureReal_z₁₁] at hAr
  rw [measureReal_def, cond_apply .of_discrete, hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  have hab : a + b ≤ P.numRelationships 1 2 := by
    by_contra hcon
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hAr
    simp at hAr
    exact hA0 hAr
  rw [joint_distribution P a b c hab, inv_mul_eq_div, div_eq_iff hA0, hAr]
  have h2 : (2 : ℝ) - p ≠ 0 := by have := p.2.2; linarith
  have h3 : 1 - (p : ℝ) / (2 - p) = 2 * (1 - p) / (2 - p) := by field_simp; ring
  have h4 : 1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) := by ring
  have h5 : ((P.numRelationships 1 2)! : ℝ) / (a ! * b ! * (P.numRelationships 1 2 - (a + b))!) =
      (P.numRelationships 1 2).choose (a + b) * (a + b).choose a := by
    rw [Nat.cast_choose ℝ hab, Nat.cast_choose ℝ (Nat.le_add_right a b), Nat.add_sub_cancel_left]
    have := Nat.factorial_ne_zero (a + b)
    field_simp
  rw [h3, h4, h5, div_pow, div_pow, mul_pow, mul_pow, pow_add]
  field_simp
  simp only [mul_pow]
  ring

/-- **Equation (1)** (`eq:1`). The joint distribution of `x₁₁` and `z₁₁` is the product of the
distribution of `x₁₁`, which depends on `M₁₁` only, and that of `z₁₁`, which depends on `T₁₁` only.
-/
theorem equation1 :
    (∀ a c : ℕ, setBer(Set.univ, p).real
        {S | P.observedAtLeast 1 2 1 1 S = a ∧ P.sampledOutside 1 2 S = c} =
      setBer(Set.univ, p).real {S | P.observedAtLeast 1 2 1 1 S = a} *
        setBer(Set.univ, p).real {S | P.sampledOutside 1 2 S = c}) ∧
    IndepFun (P.observedAtLeast 1 2 1 1) (P.sampledOutside 1 2) setBer(Set.univ, p) := by
  exact ⟨measureReal_x₁₁_z₁₁ P, indepFun_x₁₁_z₁₁ P⟩

/-- **Section 2** (`s2:blackwell`). Blackwell's method: to any estimator `M⁺` based on `(x₁₁, z₁₁)`
and any value `T` of `T₁₁` there corresponds an estimator `M⁺⁺` based on `x₁₁` that has at every
population with this `T₁₁` the expected value of `M⁺` and a variance no larger. -/
theorem exists_estimator_of_x₁₁ (hp : (0 : ℝ) < p) (Mplus : ℕ → ℕ → ℝ) (T : ℕ) :
    ∃ Mplusplus : ℕ → ℝ, ∀ (N : ℕ) (Q : Population (Fin N) 1), Q.numOutside 1 2 = T →
      ∫ S, Mplusplus (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p) =
        ∫ S, Mplus (Q.observedAtLeast 1 2 1 1 S) (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) ∧
      Var[fun S => Mplusplus (Q.observedAtLeast 1 2 1 1 S); setBer(Set.univ, p)] ≤
        Var[fun S => Mplus (Q.observedAtLeast 1 2 1 1 S) (Q.sampledOutside 1 2 S);
          setBer(Set.univ, p)] := by
  refine ⟨improve 2 1 p T fun y => Mplus (total y) y.2, fun N Q hQ => ⟨?_, ?_⟩⟩
  · have h1 :=
        Q.integral_simplified (p := p) (s := 1) (g := 2) (t := 1) (d := 1) le_rfl (.inl le_rfl)
      fun y => improve 2 1 p T (fun y => Mplus (total y) y.2) (total y)
    have h2 :=
      Q.integral_simplified (p := p) (s := 1) (g := 2) (t := 1) (d := 1) le_rfl (.inl le_rfl)
      fun y => Mplus (total y) y.2
    rw [hQ, integral_improve hp (by norm_num)] at h1
    rw [hQ, ← h1] at h2
    simp only [Population.total_simplified] at h2
    exact h2.symm
  · have h1 :=
        Q.variance_simplified (p := p) (s := 1) (g := 2) (t := 1) (d := 1) le_rfl (.inl le_rfl)
      fun y => improve 2 1 p T (fun y => Mplus (total y) y.2) (total y)
    have h2 :=
      Q.variance_simplified (p := p) (s := 1) (g := 2) (t := 1) (d := 1) le_rfl (.inl le_rfl)
      fun y => Mplus (total y) y.2
    have h3 := variance_improve_le (g := 2) (d := 1) hp (by norm_num) (Q.numRelationships 1 2) T
      fun y => Mplus (total y) y.2
    rw [hQ] at h1 h2
    rw [← h1, ← h2] at h3
    simp only [Population.total_simplified] at h3
    exact h3

private lemma tailProb_two_one : tailProb 2 1 p = p * (2 - p) := by rw [tailProb_one]; ring

/-- The success probability `1 - (1 - p) ^ 2 = p (2 - p)` of `x₁₁`. -/
private lemma exists_prob (hp : (0 : ℝ) < p) : ∃ r : I, (r : ℝ) = p * (2 - p) ∧ (0 : ℝ) < r ∧
    ∀ (N : ℕ) (Q : Population (Fin N) 1),
      HasLaw (Q.observedAtLeast 1 2 1 1) Bin(Q.numRelationships 1 2, r) setBer(Set.univ, p) := by
  have h2 : (0 : ℝ) < 2 - p := by have := p.2.2; linarith
  refine ⟨⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩, tailProb_two_one, tailProb_pos hp (by norm_num),
    fun N Q => ?_⟩
  obtain ⟨r, hr, h⟩ := (hasLaw_x₁₁ (p := p) Q).1
  rwa [show r = ⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩ from
    Subtype.ext (hr.trans (tailProb_one 2 p).symm)] at h

private lemma integral_div_binomial {r : I} (hr : (0 : ℝ) < r) (M : ℕ) :
    ∫ x : ℕ, (x : ℝ) / r ∂Bin(M, r) = M := by
  rcases M with _ | M
  · simp [binomial_zero]
  · have := integral_mul_pow_binomial M r 1
    simp only [one_pow, mul_one, add_sub_cancel] at this
    rw [integral_div, this]; push_cast; field_simp

/-- **Section 2** (`s2:unique`). `M̂₁₁ = x₁₁ / (p (2 - p))` is the only unbiased estimator of `M₁₁`
that is based on `x₁₁`: the equations `∑ g(x₁₁) Pr{x₁₁} = M₁₁` for `M₁₁ = 0, 1, 2, …` define `g`
recursively. -/
theorem unique_estimator_of_x₁₁ (hp : (0 : ℝ) < p) (f : ℕ → ℝ) :
    (∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ↔
    ∀ x : ℕ, f x = x / (p * (2 - p)) := by
  obtain ⟨r, hr, hr0, hlaw⟩ := exists_prob hp
  have hE (N : ℕ) (Q : Population (Fin N) 1) :
      ∫ S, f (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p) =
      ∫ x, f x ∂Bin(Q.numRelationships 1 2, r) :=
    (hlaw N Q).integral_comp (f := f) Measurable.of_discrete.aestronglyMeasurable
  simp_rw [hE, ← hr]
  constructor
  · intro h x
    have h0 : (fun x : ℕ => f x - x / r) = 0 := by
      refine eq_zero_of_forall_integral_binomial_eq_zero hr0 fun M => ?_
      obtain ⟨N, Q, hQ, -⟩ := Population.exists_population (s := 1) (k := 1) le_rfl le_rfl M 0
        (Or.inr (by simp [Population.Exceptional]))
      have h1 := h N Q
      rw [show Q.numRelationships 1 2 = M from hQ] at h1
      rw [integral_sub (integrable_binomial _) (integrable_binomial _), h1,
        integral_div_binomial hr0,
        sub_self]
    exact sub_eq_zero.1 (congrFun h0 x)
  · intro h N Q
    simp_rw [h]
    exact integral_div_binomial hr0 _

/-- The expected value of a function of `(x₁₁, z₁₁)`: the two are independent and binomial. -/
lemma integral_total_snd (f : ℕ → ℕ → ℝ) (M T : ℕ) :
    ∫ y, f (total y) y.2 ∂simplifiedLaw 2 1 p M T =
      ∫ z, ∫ x, f x z ∂Bin(M, ⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩) ∂Bin(T, p) := by
  have hlaw : HasLaw (fun y : (Finset.Icc 1 2 → ℕ) × ℕ => (total y, y.2))
      (Bin(M, ⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩).prod Bin(T, p)) (simplifiedLaw 2 1 p M T) :=
    IndepFun.hasLaw_prod (hasLaw_total M T) (hasLaw_snd M T)
      ((indepFun_simplifiedLaw M T).comp
        (Measurable.of_discrete (f := fun w : Finset.Icc 1 2 → ℕ => ∑ j, w j)) measurable_id)
  have h1 := hlaw.integral_comp (f := fun u : ℕ × ℕ => f u.1 u.2)
    Measurable.of_discrete.aestronglyMeasurable
  refine h1.trans (integral_prod_symm _ ?_)
  have hm :=
    (memLp_simplifiedLaw (g := 2) (d := 1) (p := p) M T fun y => f (total y) y.2).integrable
    (by norm_num)
  rw [← hlaw.map_eq]
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hlaw.aemeasurable).2 hm

/-- **Section 2** (`s2:unique-xz`), under the premise of the paper: for a parameter `(M, T)` that
ranges through a Cartesian product, `M̂₁₁` is the only function of `(x₁₁, z₁₁)` that is an unbiased
estimator of `M`. -/
theorem unique_estimator_of_x₁₁_z₁₁_cartesian (hp : (0 : ℝ) < p) (f : ℕ → ℕ → ℝ) :
    (∀ M T : ℕ, ∫ y, f (total y) y.2 ∂simplifiedLaw 2 1 p M T = M) ↔
      ∀ x z : ℕ, f x z = x / (p * (2 - p)) := by
  set r : I := ⟨tailProb 2 1 p, tailProb_mem 2 1 p⟩ with hrdef
  have hr : (r : ℝ) = p * (2 - p) := by change tailProb 2 1 p = _; rw [tailProb_one]; ring
  have hr0 : (0 : ℝ) < r := tailProb_pos hp (by norm_num)
  have hE : ∀ M T : ℕ, ∫ y, f (total y) y.2 ∂simplifiedLaw 2 1 p M T =
      ∫ z, ∫ x, f x z ∂Bin(M, r) ∂Bin(T, p) := integral_total_snd (p := p) f
  simp_rw [hE, ← hr]
  constructor
  · intro h x z
    have h1 (M : ℕ) : (fun z => ∫ x, f x z ∂Bin(M, r) - M) = 0 := by
      refine eq_zero_of_forall_integral_binomial_eq_zero hp fun T => ?_
      rw [integral_sub (integrable_binomial _) (integrable_binomial _), h M T]
      simp
    have h2 : (fun x : ℕ => f x z - x / r) = 0 := by
      refine eq_zero_of_forall_integral_binomial_eq_zero hr0 fun M => ?_
      rw [integral_sub (integrable_binomial _) (integrable_binomial _), integral_div_binomial hr0]
      exact congrFun (h1 M) z
    exact sub_eq_zero.1 (congrFun h2 x)
  · intro h M T
    simp_rw [h, integral_div_binomial hr0]
    simp

/-- **Section 2** (`s2:unique-xz-false`). `M̂₁₁` is not the only function of `(x₁₁, z₁₁)` that is an
unbiased estimator of `M₁₁` for every population, because `(M₁₁, T₁₁)` is never `(0, 1)` nor
`(0, 2)`. The paper claims in parentheses that it is (p. 153). Its introduction (p. 149) calls the
estimator the only unbiased one based on the sufficient statistic: that is true of `x₁₁`
(`unique_estimator_of_x₁₁`), and not of `(x₁₁, z₁₁)`. -/
theorem not_unique_estimator_of_x₁₁_z₁₁ (hp0 : (0 : ℝ) < p) :
    ∃ f : ℕ → ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) 1),
        ∫ S, f (Q.observedAtLeast 1 2 1 1 S) (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) =
          Q.numRelationships 1 2) ∧
      ∃ x z : ℕ, f x z ≠ x / (p * (2 - p)) := by
  obtain ⟨r, hr, hr0, hlaw⟩ := exists_prob hp0
  let c : ℕ → ℝ := fun x => (x.choose 0 : ℝ) * (-(1 - r) / r) ^ (x - 0) / (r : ℝ) ^ 0
  let d : ℕ → ℝ := fun z => (z.choose 1 : ℝ) * (-(1 - p) / p) ^ (z - 1) / (p : ℝ) ^ 1
  refine ⟨fun x z => x / (p * (2 - p)) + c x * d z, fun N Q => ?_, 0, 1, ?_⟩
  · have hx := (hasLaw_x₁₁ (p := p) Q).2.2.2 hp0
    have hc : ∫ S, c (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p) =
        if Q.numRelationships 1 2 = 0 then 1 else 0 :=
      ((hlaw N Q).integral_comp (f := c) Measurable.of_discrete.aestronglyMeasurable).trans
        (integral_indicator_estimator hr0 _ 0)
    have hd : ∫ S, d (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) =
        if Q.numOutside 1 2 = 1 then 1 else 0 :=
      ((Q.hasLaw_sampledOutside p).integral_comp (f := d)
        Measurable.of_discrete.aestronglyMeasurable).trans (integral_indicator_estimator hp0 _ 1)
    have hcd :
        ∫ S, c (Q.observedAtLeast 1 2 1 1 S) * d (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) =
        (∫ S, c (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p)) *
          ∫ S, d (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) :=
      ((indepFun_x₁₁_z₁₁ Q).comp (Measurable.of_discrete (f := c))
        (Measurable.of_discrete (f := d))).integral_fun_mul_eq_mul_integral
        (integrable_of_finite' _).aestronglyMeasurable
          (integrable_of_finite' _).aestronglyMeasurable
    rw [integral_add (integrable_of_finite' _) (integrable_of_finite' _), hx, hcd, hc, hd]
    split_ifs with h1 h2
    · exact absurd (Or.inl ⟨h2.ge, h2.le⟩)
        (Population.not_exceptional (s := 1) (k := 1) le_rfl Q h1)
    all_goals simp
  · simp only [c, d]
    simp [hp0.ne']

private lemma cast_observedAtLeast (S : Set V) : (P.observedAtLeast 1 2 1 1 S : ℝ) =
    (P.observed 1 2 1 S 1 : ℝ) + P.observed 1 2 1 S 2 := by
  rw [(counts P S).2.2.2]; push_cast; ring

/-- **Theorem 1** (`thm:1`), under the premise of the paper's proof: if the parameter `(M, T)` of
the joint law of the simplified set of data ranges through the Cartesian product of `{0, 1, 2, …}`
with itself, `M̂₁₁` has minimum variance among all unbiased estimators of `M` based on these data.
-/
theorem theorem1_cartesian (hp : (0 : ℝ) < p) {f : (Finset.Icc 1 2 → ℕ) × ℕ → ℝ}
    (hf : ∀ M T : ℕ, ∫ y, f y ∂simplifiedLaw 2 1 p M T = M) (M T : ℕ) :
    Var[fun y => (total y : ℝ) / (p * (2 - p)); simplifiedLaw 2 1 p M T] ≤
      Var[f; simplifiedLaw 2 1 p M T] := by
  have h := variance_Mhat_le_of_cartesian (s := 1) (k := 1) hp le_rfl hf M T
  rw [show 1 - (1 - (p : ℝ)) ^ (1 + 1) = p * (2 - p) by ring] at h
  exact h

/-- **Theorem 1** (`thm:1`), corrected. If the population characteristics, its size included, are
completely unknown, the estimator `M̂₁₁` has minimum variance among all unbiased estimators of `M₁₁`
based on the simplified set of data `(w₁₁₁, w₁₁₂, z₁₁)` when `s = k = 1`, at every population except
those with exactly one mutual relationship and one or two other individuals. The population without
individuals counts as a population: if it is excluded, the population of two individuals who would
name each other is an exception too (`theorem1_counterexample_of_nonempty`). -/
theorem theorem1 (hp : (0 : ℝ) < p) {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S)
        ∂setBer(Set.univ, p) = Q.numRelationships 1 2)
    (hP : ¬ (P.numRelationships 1 2 = 1 ∧ (P.numOutside 1 2 = 1 ∨ P.numOutside 1 2 = 2))) :
    Var[fun S => ((P.observed 1 2 1 S 1 : ℝ) + P.observed 1 2 1 S 2) / (p * (2 - p));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.observed 1 2 1 S 1) (P.observed 1 2 1 S 2) (P.sampledOutside 1 2 S);
        setBer(Set.univ, p)] := by
  have h := variance_Mhat_le (s := 1) (k := 1) P hp le_rfl le_rfl
    (f := fun y => f (y.1 ⟨1, by simp⟩) (y.1 ⟨2, by simp⟩) y.2) hf fun ⟨h1, h2⟩ => hP ⟨h1, by
      rcases h2 with h2 | h2
      · exact Or.inl (le_antisymm h2.2 h2.1)
      · exact Or.inr h2.2⟩
  rw [show 1 - (1 - (p : ℝ)) ^ (1 + 1) = p * (2 - p) by ring] at h
  simp_rw [← cast_observedAtLeast]
  exact h

/-- The variance of an estimator based on `w₁₁₁` and `w₁₁₂` depends on the population through `M₁₁`
only. -/
private lemma variance_observed (f : ℕ → ℕ → ℝ) :
    Var[fun S => f (P.observed 1 2 1 S 1) (P.observed 1 2 1 S 2); setBer(Set.univ, p)] =
      Var[fun w => f (w ⟨1, by simp⟩) (w ⟨2, by simp⟩);
        countLaw 2 1 p (P.numRelationships 1 2)] := by
  rw [← (P.hasLaw_observed (s := 1) (g := 2) (t := 1) (d := 1) p le_rfl (Or.inl le_rfl)).map_eq,
    variance_map (measurable_of_countable _).aemeasurable Measurable.of_discrete.aemeasurable]
  rfl

/-- **Section 2** (`s2:mvu-w`). `M̂₁₁` has the smallest variance among all functions of `w₁₁₁` and
`w₁₁₂` that are unbiased estimators of `M₁₁`. This follows from Theorem 1: the variances depend on
`M₁₁` only, and Theorem 1 holds at the populations without individuals outside the mutual
relationships. -/
theorem variance_Mhat_le_of_w (hp : (0 : ℝ) < p) {f : ℕ → ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) ∂setBer(Set.univ, p) =
        Q.numRelationships 1 2) :
    Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)); setBer(Set.univ, p)] ≤
      Var[fun S => f (P.observed 1 2 1 S 1) (P.observed 1 2 1 S 2); setBer(Set.univ, p)] := by
  obtain ⟨N, Q, hM, hT⟩ := Population.exists_population (s := 1) (k := 1) le_rfl le_rfl
    (P.numRelationships 1 2) 0 (Or.inr (by simp [Population.Exceptional]))
  have hT' : Q.numOutside 1 2 = 0 := hT
  have h := theorem1 Q hp (f := fun a b _ => f a b) hf (by omega)
  simp_rw [cast_observedAtLeast]
  have hM' : Q.numRelationships 1 2 = P.numRelationships 1 2 := hM
  rw [variance_observed Q fun a b => ((a : ℝ) + b) / (p * (2 - p)), variance_observed Q f, hM'] at h
  rw [variance_observed P fun a b => ((a : ℝ) + b) / (p * (2 - p)), variance_observed P f]
  exact h

/-- The simplified set of data, from the three numbers `w₁₁₁`, `w₁₁₂` and `z₁₁`. -/
private lemma simplified_eq (S : Set V) : P.simplified 1 2 1 1 S =
    (fun j : Finset.Icc 1 2 => if (j : ℕ) = 1 then P.observed 1 2 1 S 1 else P.observed 1 2 1 S 2,
      P.sampledOutside 1 2 S) := by
  refine Prod.ext (funext fun ⟨j, hj⟩ => ?_) rfl
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  interval_cases j <;> rfl

/-- **Theorem 1** (`thm:1-false`). Theorem 1 fails as stated in the paper: for `T = 1` and for
`T = 2` there is an estimator, based on the simplified set of data and unbiased for every
population, that has a smaller variance than `M̂₁₁` at every population with one mutual relationship
and `T` other individuals; and there are such populations. -/
theorem theorem1_counterexample (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {T : ℕ}
    (hT : T = 1 ∨ T = 2) :
    (∃ f : ℕ → ℕ → ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) 1),
        ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S)
          ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) 1), Q.numRelationships 1 2 = 1 → Q.numOutside 1 2 = T →
        Var[fun S => f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S);
            setBer(Set.univ, p)] <
          Var[fun S => ((Q.observed 1 2 1 S 1 : ℝ) + Q.observed 1 2 1 S 2) / (p * (2 - p));
            setBer(Set.univ, p)]) ∧
    ∃ (N : ℕ) (Q : Population (Fin N) 1), Q.numRelationships 1 2 = 1 ∧ Q.numOutside 1 2 = T := by
  have hE : Population.Exceptional 1 1 T := by unfold Population.Exceptional; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hvar⟩ := exists_variance_lt_Mhat (s := 1) (k := 1) hp0 hp1 le_rfl le_rfl hE
    refine ⟨fun a b c => f (fun j : Finset.Icc 1 2 => if (j : ℕ) = 1 then a else b, c),
      fun N Q => ?_,
      fun N Q hM hQ => ?_⟩
    · have h := hf N Q
      simp_rw [show ∀ S, Q.simplified 1 (1 + 1) 1 1 S = _ from simplified_eq Q] at h
      exact h
    · simp_rw [← cast_observedAtLeast]
      have h := hvar N Q hM hQ
      simp_rw [show ∀ S, Q.simplified 1 (1 + 1) 1 1 S = _ from simplified_eq Q,
        show 1 - (1 - (p : ℝ)) ^ (1 + 1) = p * (2 - p) by ring] at h
      exact h
  · exact Population.exists_population (s := 1) (k := 1) le_rfl le_rfl 1 T (Or.inl le_rfl)

/-- **Theorem 1** (`thm:1-nonempty`). If only the populations with at least one individual are
considered, Theorem 1 also fails for `T = 0`: there is an estimator, based on the simplified set of
data and unbiased for every nonempty population, that has a smaller variance than `M̂₁₁` at the
population of two individuals who would name each other. -/
theorem theorem1_counterexample_of_nonempty (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    (∃ f : ℕ → ℕ → ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) 1), 1 ≤ N →
        ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S)
          ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) 1), Q.numRelationships 1 2 = 1 → Q.numOutside 1 2 = 0 →
        Var[fun S => f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S);
            setBer(Set.univ, p)] <
          Var[fun S => ((Q.observed 1 2 1 S 1 : ℝ) + Q.observed 1 2 1 S 2) / (p * (2 - p));
            setBer(Set.univ, p)]) ∧
    ∃ Q : Population (Fin 2) 1, Q.numRelationships 1 2 = 1 ∧ Q.numOutside 1 2 = 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hvar⟩ := exists_variance_lt_Mhat_of_nonempty (s := 1) (k := 1) hp0 hp1 le_rfl
    refine ⟨fun a b c => f (fun j : Finset.Icc 1 2 => if (j : ℕ) = 1 then a else b, c),
      fun N Q hN => ?_, fun N Q hM hQ => ?_⟩
    · have h := hf N Q hN
      simp_rw [show ∀ S, Q.simplified 1 (1 + 1) 1 1 S = _ from simplified_eq Q] at h
      exact h
    · simp_rw [← cast_observedAtLeast]
      have h := hvar N Q hM hQ
      simp_rw [show ∀ S, Q.simplified 1 (1 + 1) 1 1 S = _ from simplified_eq Q,
        show 1 - (1 - (p : ℝ)) ^ (1 + 1) = p * (2 - p) by ring] at h
      exact h
  · obtain ⟨N, Q, hM, hT⟩ := Population.exists_population (s := 1) (k := 1) le_rfl le_rfl 1 0
      (Or.inl le_rfl)
    have h := Q.mul_numRelationships_add_numOutside 1 (1 + 1)
    rw [hM, hT, Fintype.card_fin] at h
    obtain rfl : N = 2 := by omega
    exact ⟨Q, hM, hT⟩

end Goodman1961
