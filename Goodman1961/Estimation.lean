module

public import Goodman1961.Blocks
public import Goodman1961.Constructions
public import Goodman1961.Basic.Probability.BinomialCompleteness
public import Goodman1961.Multinomial
public import Goodman1961.External.Blackwell1947.RaoBlackwell

/-!
# Minimum variance estimation of the number of relationships

The argument of the paper's Theorem 1, for any `s` and `k`, on the joint law
`simplifiedLaw g d p M T` of the counts `w_j` of the relationships with `j ≥ d` individuals in the
sample and of the number `z` of the other sampled individuals. Given `(x, z)`, where `x` is the
total of the `w_j`, the law of `(w, z)` does not depend on `M` and `T`
(`hasCondDistrib_simplifiedLaw`): `(x, z)` is sufficient. Since `x` and `z` are independent and the
law of `z` depends on `T` only, the law of `(x, z)` given `x` does not depend on `M`
(`hasCondDistrib_total`). By Blackwell's theorem, each estimator based on `(w, z)` has an estimator
based on `x` with the same expectation for all `M` at this `T`, and no larger variance. The
equations for `M = 0, 1, 2, …` determine the unbiased estimator based on `x` step by step: it is
`x / π`, where `π` is the probability that a relationship is counted.

Departure from the paper: its Theorem 1 takes for granted that every pair `(M, T)` occurs. When no
population has `M = 0` with this `T`, the equation for `M = 0` is missing, and the others leave the
estimator based on `x` undetermined up to a multiple of `(-(1 - π) / π) ^ x`. This function is
uncorrelated with `x` when `M ≥ 2`, so the variance of `x / π` is still the smallest, except for
`M = 1` (`variance_binomial_le`, `variance_le_of_unbiased`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {g d : ℕ} {p : I}

/-- The class of a relationship by the number of its sampled individuals: this number when it is
between `d` and `g`, and `none` when it is less than `d`. -/
def cell (g d j : ℕ) : Option (Finset.Icc d g) :=
  if h : j ∈ Finset.Icc d g then some ⟨j, h⟩ else none

lemma cell_eq_some {j : ℕ} {i : Finset.Icc d g} : cell g d j = some i ↔ j = i := by
  unfold cell
  split_ifs with h
  · simp [Subtype.ext_iff]
  · simp only [false_iff]
    rintro rfl; exact h i.2

instance : MeasurableSpace (Option (Finset.Icc d g)) := ⊤

instance : DiscreteMeasurableSpace (Option (Finset.Icc d g)) := ⟨fun _ => trivial⟩

/-- The law of the class of a relationship. -/
noncomputable def cellLaw (g d : ℕ) (p : I) : Measure (Option (Finset.Icc d g)) :=
  Bin(g, p).map (cell g d)

instance : IsProbabilityMeasure (cellLaw g d p) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

lemma cellLaw_real_some (j : Finset.Icc d g) :
    (cellLaw g d p).real {some j} = (g.choose j : ℝ) * (p : ℝ) ^ (j : ℕ) * (1 - p) ^ (g - j) := by
  rw [cellLaw, map_measureReal_apply .of_discrete (measurableSet_singleton _),
    ← binomial_real_singleton]
  congr 1; ext i; simp [cell_eq_some]

/-- The law of the number of sampled individuals of a relationship, given that it is at least `d`.
-/
noncomputable def tailLaw (g d : ℕ) (p : I) : Measure (Finset.Icc d g) :=
  ∑ j : Finset.Icc d g,
    ENNReal.ofReal ((g.choose j : ℝ) * (p : ℝ) ^ (j : ℕ) * (1 - p) ^ (g - j) / tailProb g d p) •
      Measure.dirac j

lemma tailLaw_real_singleton (hp : (0 : ℝ) < p) (hd : d ≤ g) (j : Finset.Icc d g) :
    (tailLaw g d p).real {j} =
      (g.choose j : ℝ) * (p : ℝ) ^ (j : ℕ) * (1 - p) ^ (g - j) / tailProb g d p := by
  classical
  rw [tailLaw, measureReal_def, sum_apply, Finset.sum_eq_single j]
  · simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton j), smul_eq_mul,
      mul_one]
    exact ENNReal.toReal_ofReal (div_nonneg binomial_nonneg (tailProb_pos hp hd).le)
  · intro i _ hij
    simp [hij]
  · simp

lemma isProbabilityMeasure_tailLaw (hp : (0 : ℝ) < p) (hd : d ≤ g) :
    IsProbabilityMeasure (tailLaw g d p) := by
  have hf : IsFiniteMeasure (tailLaw g d p) := by
    refine ⟨?_⟩
    rw [tailLaw, sum_apply]
    refine ENNReal.sum_lt_top.2 fun j _ => ?_
    simp
  have h : (tailLaw g d p).real Set.univ = 1 := by
    rw [← Finset.coe_univ, ← sum_measureReal_singleton]
    simp_rw [tailLaw_real_singleton hp hd]
    rw [← Finset.sum_div, Finset.sum_coe_sort (Finset.Icc d g)
      fun j => (g.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (g - j), ← tailProb,
      div_self (tailProb_pos hp hd).ne']
  exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact h⟩

lemma measurable_comp_some : Measurable
    fun (N : Option (Finset.Icc d g) → ℕ) (j : Finset.Icc d g) => N (some j) :=
  .of_eval fun j => measurable_pi_apply (some j)

/-- The joint law of the numbers `w_j`, `d ≤ j ≤ g`, of relationships with `j` individuals in the
sample, when there are `M` relationships: the counts of `M` independent draws of a class. -/
noncomputable def countLaw (g d : ℕ) (p : I) (M : ℕ) : Measure (Finset.Icc d g → ℕ) :=
  (multinomialMeasure M (cellLaw g d p)).map fun N j => N (some j)

instance (M : ℕ) : IsProbabilityMeasure (countLaw g d p M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_comp_some.aemeasurable).2 inferInstance

/-- The joint law of the numbers `w_j`, `d ≤ j ≤ g`, of relationships with `j` individuals in the
sample, and of the number `z` of the sampled individuals who are in no relationship, when there are
`M` relationships and `T` individuals who are in none: `z` is binomial and independent of `w`. -/
noncomputable def simplifiedLaw (g d : ℕ) (p : I) (M T : ℕ) : Measure ((Finset.Icc d g → ℕ) × ℕ) :=
  (countLaw g d p M).prod Bin(T, p)

instance (M T : ℕ) : IsProbabilityMeasure (simplifiedLaw g d p M T) := by
  unfold simplifiedLaw; infer_instance

/-- The total `x` of the counts `w_j`. -/
def total (y : (Finset.Icc d g → ℕ) × ℕ) : ℕ := ∑ j, y.1 j

lemma measurable_total : Measurable (total (g := g) (d := d)) := measurable_of_countable _

/-- **Section 2** (`s2:Pr-x`), for any `s` and `k`. The total `x` is binomial. -/
theorem hasLaw_total (M T : ℕ) :
    HasLaw total Bin(M, ⟨tailProb g d p, tailProb_mem g d p⟩) (simplifiedLaw g d p M T) := by
  have h1 : (cellLaw g d p).real {none}ᶜ = (⟨tailProb g d p, tailProb_mem g d p⟩ : I) := by
    have h2 : ({none}ᶜ : Set (Option (Finset.Icc d g))) =
        ((Finset.univ.map .some : Finset (Option (Finset.Icc d g))) : Set _) := by
      ext a; cases a <;> simp
    rw [h2, ← sum_measureReal_singleton, Finset.sum_map]
    simp only [Function.Embedding.some_apply, cellLaw_real_some]
    exact Finset.sum_coe_sort (Finset.Icc d g)
      fun j => (g.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (g - j)
  have h := hasLaw_sum_multinomialMeasure M (cellLaw g d p) h1
  have h3 : HasLaw (fun w : Finset.Icc d g → ℕ => ∑ j, w j)
      Bin(M, ⟨tailProb g d p, tailProb_mem g d p⟩)
      (countLaw g d p M) := by
    refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
    rw [countLaw, Measure.map_map (measurable_of_countable _) measurable_comp_some,
      ← h.map_eq]
    rfl
  exact h3.comp measurePreserving_fst.hasLaw

/-- **Equation (1)** (`eq:1`), for any `s` and `k`. The number `z` is independent of the counts
`w_j`, so of their total `x`; the law of `x` depends on `M` only, and that of `z` on `T` only. -/
theorem indepFun_simplifiedLaw (M T : ℕ) :
    IndepFun (Prod.fst : (Finset.Icc d g → ℕ) × ℕ → _) Prod.snd (simplifiedLaw g d p M T) := by
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The number `z` is binomial. -/
theorem hasLaw_snd (M T : ℕ) : HasLaw Prod.snd Bin(T, p) (simplifiedLaw g d p M T) := by
  exact measurePreserving_snd.hasLaw

/-- Given their total `x`, the counts `w_j` are those of `x` independent draws from a law that does
not depend on `M`. -/
theorem hasCondDistrib_fst (hp : (0 : ℝ) < p) (hd : d ≤ g) (M T : ℕ) :
    HasCondDistrib Prod.fst total (multinomialKernel (tailLaw g d p))
      (simplifiedLaw g d p M T) := by
  have := isProbabilityMeasure_tailLaw hp hd
  have h := hasCondDistrib_multinomialMeasure (N := id) (P := multinomialMeasure M (cellLaw g d p))
    (ν := cellLaw g d p) (ρ := tailLaw g d p) (r := ⟨tailProb g d p, tailProb_mem g d p⟩) (M := M)
    measurable_id HasLaw.id fun j => by
      rw [cellLaw_real_some, tailLaw_real_singleton hp hd,
        mul_div_cancel₀ _ (tailProb_pos hp hd).ne']
  refine ⟨(measurable_total.prodMk measurable_fst).aemeasurable, ?_⟩
  have h1 := h.map_eq
  have e1 : (simplifiedLaw g d p M T).map (fun y => (total y, y.1)) =
      (countLaw g d p M).map fun w => (∑ j, w j, w) := by
    conv_rhs => rw [← (measurePreserving_fst (μ := countLaw g d p M) (ν := Bin(T, p))).map_eq]
    rw [Measure.map_map (measurable_of_countable _) measurable_fst]
    rfl
  have e2 : (simplifiedLaw g d p M T).map total =
      (multinomialMeasure M (cellLaw g d p)).map fun N => ∑ j : Finset.Icc d g, N (some j) := by
    have e3 : (total : (Finset.Icc d g → ℕ) × ℕ → ℕ) = Prod.fst ∘ fun y => (total y, y.1) := rfl
    rw [e3, ← Measure.map_map measurable_fst (measurable_of_countable _), e1,
      Measure.map_map measurable_fst (measurable_of_countable _), countLaw,
      Measure.map_map (measurable_of_countable _) measurable_comp_some]
    rfl
  rw [e1, e2, countLaw, Measure.map_map (measurable_of_countable _) measurable_comp_some]
  exact h1

/-- **Section 2** (`s2:cond`), for any `s` and `k`. Sufficiency of `(x, z)`: given `(x, z)`, the law
of `(w, z)` depends neither on `M` nor on `T`. -/
theorem hasCondDistrib_simplifiedLaw (hp : (0 : ℝ) < p) (hd : d ≤ g) (M T : ℕ) :
    HasCondDistrib id (fun y => (total y, y.2))
      (multinomialKernel (tailLaw g d p) ∥ₖ (Kernel.id : Kernel ℕ ℕ))
        (simplifiedLaw g d p M T) := by
  have := isProbabilityMeasure_tailLaw hp hd
  exact (hasCondDistrib_fst hp hd M T).prodMk_of_indepFun measurable_total measurable_fst
    measurable_snd ((indepFun_simplifiedLaw M T).comp (φ := fun w => (∑ j, w j, w))
      (measurable_of_countable _) measurable_id)

/-- Given `x`, the law of `(x, z)` depends on `T` only, because `x` and `z` are independent. -/
theorem hasCondDistrib_total (M T : ℕ) :
    HasCondDistrib (fun y => (total y, y.2)) total (Kernel.id ×ₖ Kernel.const ℕ Bin(T, p))
      (simplifiedLaw g d p M T) := by
  classical
  refine hasCondDistrib_of_singleton measurable_total (measurable_total.prodMk measurable_snd) ?_
  rintro x ⟨x', z⟩
  have h1 : ({(x', z)} : Set (ℕ × ℕ)) = {x'} ×ˢ {z} := by simp
  have hi : IndepFun total Prod.snd (simplifiedLaw g d p M T) :=
    (indepFun_simplifiedLaw M T).comp (φ := fun w : Finset.Icc d g → ℕ => ∑ j, w j)
      (measurable_of_countable _) measurable_id
  have h2 := hi.measure_inter_preimage_eq_mul {x} {z} (measurableSet_singleton _)
      (measurableSet_singleton _)
  have h3 := (hasLaw_snd (g := g) (d := d) (p := p) M T).measureReal_eq (p := fun m => m = z)
    (measurableSet_singleton z)
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, h1, measureReal_prod_prod,
    measureReal_def (Measure.dirac x), Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hx : x = x'
  · subst hx
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one,
      one_mul]
    have h4 : Bin(T, p).real {z} = (simplifiedLaw g d p M T).real (Prod.snd ⁻¹' {z}) := h3.symm
    rw [h4]
    simp only [measureReal_def]
    refine Eq.trans ?_ ((congrArg ENNReal.toReal h2).trans ENNReal.toReal_mul)
    congr 2; ext y; simp
  · have : {y : (Finset.Icc d g → ℕ) × ℕ | total y = x ∧ (total y, y.2) = (x', z)} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, h', _⟩; exact hx (h.symm.trans h')
    rw [this]; simp [hx]

/-- A function is in `L²` for a finite measure that is concentrated on a finite set. -/
lemma memLp_two_of_ae_mem_finite {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] {μ : Measure α} [IsFiniteMeasure μ] {F : Set α} (hF : F.Finite)
    (h : ∀ᵐ y ∂μ, y ∈ F) (f : α → ℝ) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := (hF.image fun y => ‖f y‖).bddAbove
  refine MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable C ?_
  filter_upwards [h] with y hy
  exact hC ⟨y, hy, rfl⟩

lemma memLp_simplifiedLaw (M T : ℕ) (f : (Finset.Icc d g → ℕ) × ℕ → ℝ) :
    MemLp f 2 (simplifiedLaw g d p M T) := by
  refine memLp_two_of_ae_mem_finite (F := {w | ∀ j, w j ≤ M} ×ˢ Set.Iic T) ?_ ?_ f
  · refine Set.Finite.prod ?_ (Set.finite_Iic T)
    exact Set.Finite.pi' fun _ => Set.finite_Iic M
  · filter_upwards [ae_le_of_hasLaw_binomial (hasLaw_total (g := g) (d := d) (p := p) M T),
      ae_le_of_hasLaw_binomial (hasLaw_snd (g := g) (d := d) (p := p) M T)] with y h1 h2
    exact ⟨fun j => (Finset.single_le_sum (f := y.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans h1, h2⟩

/-- **Section 2** (`s2:unique`), for any `s` and `k`, and without the equation for `n = 0`. An
unbiased estimator `φ(x)` of `n` based on a binomial variable `x` of law `Bin(n, r)`, for all
`n ≥ 1`, has at each `n` a variance no smaller than that of `x / r`, if `φ(0) = 0` (the equation for
`n = 0`) or `n ≠ 1`. If `φ(0) = 0`, then `φ(x) = x / r`; otherwise `φ(x) - x / r` is a multiple of
`(-(1 - r) / r) ^ x`, which is uncorrelated with `x` for `n ≥ 2`.

The case `φ(0) = 0` is the paper's argument. Departure from the paper: the case `φ(0) ≠ 0` is not
in the paper, whose argument needs the equation for `n = 0`. -/
theorem variance_binomial_le {r : I} (hr : (0 : ℝ) < r) {φ : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ∫ x, φ x ∂Bin(n, r) = n) {n : ℕ} (hn : φ 0 = 0 ∨ n ≠ 1) :
    Var[fun x : ℕ => (x : ℝ) / r; Bin(n, r)] ≤ Var[φ; Bin(n, r)] := by
  have hL (m : ℕ) (f : ℕ → ℝ) : MemLp f 2 Bin(m, r) :=
    memLp_two_of_ae_mem_finite (Set.finite_Iic m)
      (ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, r)))) f
  have hmean (m : ℕ) : ∫ x : ℕ, (x : ℝ) ∂Bin(m, r) = m * r := by
    have h1 : HasLaw (fun x : ℕ => (x : ℝ)) Bin(ℝ, m, r) Bin(m, r) :=
      hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (P := Bin(m, r)) (by fun_prop)
    rw [integral_of_hasLaw_binomial h1, mul_comm]
  have hψ (x : ℕ) : φ x - x / r = φ 0 * (-(1 - r) / r) ^ x := by
    have := eq_mul_pow_of_forall_integral_binomial_eq_zero (f := fun x : ℕ => φ x - x / r) hr
      (fun m hm => by
        rw [integral_sub ((hL m _).integrable one_le_two) ((hL m _).integrable one_le_two), h m hm,
          integral_div, hmean, mul_div_cancel_right₀ _ hr.ne', sub_self]) x
    simpa using this
  rcases hn with h0 | h1
  · refine le_of_eq (congrArg (fun f => Var[f; Bin(n, r)]) ?_)
    ext x
    have := hψ x
    rw [h0, zero_mul] at this
    linarith
  · rcases n with _ | _ | n
    · rw [binomial_zero, variance_dirac]
      exact variance_nonneg _ _
    · exact absurd rfl h1
    · have e : φ = (fun x : ℕ => (x : ℝ) / r) + fun x => φ 0 * (-(1 - r) / r) ^ x := by
        ext x; simp only [Pi.add_apply]; rw [← hψ x]; ring
      have hcov : cov[fun x : ℕ => (x : ℝ) / r, fun x => φ 0 * (-(1 - r) / r) ^ x;
          Bin(n + 2, r)] = 0 := by
        have e1 : (fun x : ℕ => (x : ℝ) / r) * (fun x => φ 0 * (-(1 - r) / r) ^ x) =
            fun x : ℕ => (φ 0 / r) * (x * (-(1 - r) / r) ^ x) := by ext x; simp; ring
        rw [covariance_eq_sub (hL _ _) (hL _ _), e1, integral_const_mul, integral_const_mul,
          integral_pow_binomial, integral_mul_pow_binomial, mul_div_cancel₀ _ hr.ne',
          neg_add_cancel, zero_pow (by omega), zero_pow (by omega)]
        simp
      conv_rhs => rw [e]
      rw [variance_add (hL _ _) (hL _ _), hcov]
      have := variance_nonneg (fun x : ℕ => φ 0 * (-(1 - r) / r) ^ x) Bin(n + 2, r)
      linarith

/-- The estimator based on `x` that Blackwell's theorem gives for an estimator `f(w, z)`: first
`E(f(w, z) | x, z)`, then `E(· | x)`. -/
noncomputable def improve (g d : ℕ) (p : I) (T : ℕ) (f : (Finset.Icc d g → ℕ) × ℕ → ℝ)
    (x : ℕ) : ℝ :=
  ∫ u, (∫ y, f y ∂(multinomialKernel (tailLaw g d p) ∥ₖ (Kernel.id : Kernel ℕ ℕ)) u)
    ∂(Kernel.id ×ₖ Kernel.const ℕ Bin(T, p) : Kernel ℕ (ℕ × ℕ)) x

/-- **Section 2** (`s2:blackwell`), for any `s` and `k`. Blackwell's method, applied to `(x, z)` and
then to `x`: `improve g d p T f` has the expectation of `f` for all `M`. -/
theorem integral_improve (hp : (0 : ℝ) < p) (hd : d ≤ g) (M T : ℕ)
    (f : (Finset.Icc d g → ℕ) × ℕ → ℝ) :
    ∫ y, improve g d p T f (total y) ∂simplifiedLaw g d p M T =
      ∫ y, f y ∂simplifiedLaw g d p M T := by
  have := isProbabilityMeasure_tailLaw hp hd
  refine (External.Blackwell1947.integral_condExp_eq measurable_total (hasCondDistrib_total M T)
    (measurable_of_countable _).stronglyMeasurable
    ((memLp_simplifiedLaw M T _).integrable one_le_two)).trans ?_
  exact External.Blackwell1947.integral_condExp_eq (D := id)
    (measurable_total.prodMk measurable_snd)
    (hasCondDistrib_simplifiedLaw hp hd M T) (measurable_of_countable _).stronglyMeasurable
    ((memLp_simplifiedLaw M T _).integrable one_le_two)

/-- **Section 2** (`s2:blackwell`), for any `s` and `k`. The variance of `improve g d p T f` is no
larger than that of `f`. -/
theorem variance_improve_le (hp : (0 : ℝ) < p) (hd : d ≤ g) (M T : ℕ)
    (f : (Finset.Icc d g → ℕ) × ℕ → ℝ) :
    Var[fun y => improve g d p T f (total y); simplifiedLaw g d p M T] ≤
      Var[f; simplifiedLaw g d p M T] := by
  have := isProbabilityMeasure_tailLaw hp hd
  refine (External.Blackwell1947.variance_condExp_le measurable_total (hasCondDistrib_total M T)
    (measurable_of_countable _).stronglyMeasurable (memLp_simplifiedLaw M T _)).trans ?_
  exact External.Blackwell1947.variance_condExp_le (D := id)
    (measurable_total.prodMk measurable_snd)
    (hasCondDistrib_simplifiedLaw hp hd M T) (measurable_of_countable _).stronglyMeasurable
    (memLp_simplifiedLaw M T _)

/-- **Minimum variance.** Let `f(w, z)` be unbiased for `M` for all `M ≥ 1`, at a given `T`. Its
variance is no smaller than that of `x / π` at each `M`, if `f(w, z)` is also unbiased for `M = 0`,
or if `M ≠ 1`. -/
theorem variance_le_of_unbiased (hp : (0 : ℝ) < p) (hd : d ≤ g) {T : ℕ}
    {f : (Finset.Icc d g → ℕ) × ℕ → ℝ}
    (hf : ∀ M : ℕ, 1 ≤ M → ∫ y, f y ∂simplifiedLaw g d p M T = M) {M : ℕ}
    (hM : ∫ y, f y ∂simplifiedLaw g d p 0 T = 0 ∨ M ≠ 1) :
    Var[fun y => (total y : ℝ) / tailProb g d p; simplifiedLaw g d p M T] ≤
      Var[f; simplifiedLaw g d p M T] := by
  set r : I := ⟨tailProb g d p, tailProb_mem g d p⟩ with hr
  have hint (M : ℕ) (φ : ℕ → ℝ) :
      ∫ y, φ (total y) ∂simplifiedLaw g d p M T = ∫ x, φ x ∂Bin(M, r) :=
    (hasLaw_total M T).integral_comp (measurable_of_countable φ).aestronglyMeasurable
  have hvar (M : ℕ) (φ : ℕ → ℝ) :
      Var[fun y => φ (total y); simplifiedLaw g d p M T] = Var[φ; Bin(M, r)] := by
    rw [← (hasLaw_total (g := g) (d := d) (p := p) M T).map_eq,
      variance_map (measurable_of_countable φ).aemeasurable measurable_total.aemeasurable]
    rfl
  refine le_trans ?_ (variance_improve_le hp hd M T f)
  rw [hvar M (improve g d p T f), hvar M fun x => (x : ℝ) / tailProb g d p]
  refine variance_binomial_le (r := r) (tailProb_pos hp hd) (fun n hn => ?_)
    (hM.imp_left fun h => ?_)
  · rw [← hint, integral_improve hp hd, hf n hn]
  · rw [← integral_improve hp hd, hint, binomial_zero, integral_dirac] at h
    exact h

end Goodman1961
