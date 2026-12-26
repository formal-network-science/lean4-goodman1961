module

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Distributions.Binomial
public import Goodman1961.Basic.Probability.BernoulliSet

/-!
# Conditional laws on countable spaces

* `hasCondDistrib_of_singleton`: on countable spaces, a kernel is the conditional law of `Y` given
  `X` as soon as `P(X = x, Y = y) = P(X = x) κ(x){y}`.
* `HasCondDistrib.prodMk_of_indepFun`: a variable that is independent of the pair `(X, Y)` can be
  added to both sides of the conditional law of `Y` given `X`.
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped Finset

namespace ProbabilityTheory

section Countable

variable {Ω 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  [Countable 𝓧] [Countable 𝓨] [MeasurableSingletonClass 𝓧] [MeasurableSingletonClass 𝓨]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨}
  [IsMarkovKernel κ]

/-- On countable spaces, the conditional law of `Y` given `X` can be checked on points. -/
lemma hasCondDistrib_of_singleton (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ x y, P.real {ω | X ω = x ∧ Y ω = y} = P.real {ω | X ω = x} * (κ x).real {y}) :
    HasCondDistrib Y X κ P := by
  refine ⟨(hX.prodMk hY).aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_measureReal_singleton fun ⟨x, y⟩ => ?_
  have h1 : ({(x, y)} : Set (𝓧 × 𝓨)) = {x} ×ˢ {y} := by simp
  rw [map_measureReal_apply (hX.prodMk hY) (measurableSet_singleton _), h1, measureReal_def
    (P.map X ⊗ₘ κ), Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, ENNReal.toReal_mul, mul_comm,
    Measure.map_apply hX (measurableSet_singleton _)]
  refine (congrArg _ ?_).trans (h x y)
  ext ω; simp

omit [Countable 𝓧] [Countable 𝓨] in
/-- The joint probabilities of `X` and `Y`, from the conditional law of `Y` given `X`. -/
lemma HasCondDistrib.measureReal_eq (hX : Measurable X) (hY : Measurable Y)
    (h : HasCondDistrib Y X κ P) (x : 𝓧) (y : 𝓨) :
    P.real {ω | X ω = x ∧ Y ω = y} = P.real {ω | X ω = x} * (κ x).real {y} := by
  have h1 : ({(x, y)} : Set (𝓧 × 𝓨)) = {x} ×ˢ {y} := by simp
  have h2 : (P.map fun ω => (X ω, Y ω)).real {(x, y)} = (P.map X ⊗ₘ κ).real {(x, y)} := by
    rw [h.map_eq]
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  rw [map_measureReal_apply (hX.prodMk hY) (measurableSet_singleton _), h1, measureReal_def
    (P.map X ⊗ₘ κ), Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, ENNReal.toReal_mul, mul_comm,
    Measure.map_apply hX (measurableSet_singleton _)] at h2
  exact h2

/-- If `Z` is independent of `(X, Y)`, the conditional law of `(Y, Z)` given `(X, Z)` is the product
of that of `Y` given `X` and of the point mass at `Z`. -/
lemma HasCondDistrib.prodMk_of_indepFun {𝓩 : Type*} {m𝓩 : MeasurableSpace 𝓩} [Countable 𝓩]
    [MeasurableSingletonClass 𝓩] {Z : Ω → 𝓩} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (h : HasCondDistrib Y X κ P)
    (hi : IndepFun (fun ω => (X ω, Y ω)) Z P) :
    HasCondDistrib (fun ω => (Y ω, Z ω)) (fun ω => (X ω, Z ω))
      (κ ∥ₖ (Kernel.id : Kernel 𝓩 𝓩)) P := by
  classical
  refine hasCondDistrib_of_singleton (hX.prodMk hZ) (hY.prodMk hZ) ?_
  rintro ⟨x, z⟩ ⟨y, z'⟩
  have hi' : IndepFun X Z P := hi.comp measurable_fst measurable_id
  have e1 : P.real {ω | X ω = x ∧ Z ω = z} = P.real {ω | X ω = x} * P.real {ω | Z ω = z} := by
    have := hi'.measure_inter_preimage_eq_mul {x} {z} (measurableSet_singleton _)
      (measurableSet_singleton _)
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg _ this
  have e2 : P.real {ω | (X ω = x ∧ Y ω = y) ∧ Z ω = z} =
      P.real {ω | X ω = x ∧ Y ω = y} * P.real {ω | Z ω = z} := by
    have := hi.measure_inter_preimage_eq_mul {(x, y)} {z} (measurableSet_singleton _)
      (measurableSet_singleton _)
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    have e : {ω | X ω = x ∧ Y ω = y} = (fun ω => (X ω, Y ω)) ⁻¹' {(x, y)} := by ext ω; simp
    rw [e]
    refine Eq.trans ?_ (congrArg ENNReal.toReal this)
    congr 2; ext ω; simp
  have e3 : ((κ ∥ₖ (Kernel.id : Kernel 𝓩 𝓩)) (x, z)).real {(y, z')} =
      (κ x).real {y} * if z = z' then 1 else 0 := by
    have h1 : ({(y, z')} : Set (𝓨 × 𝓩)) = {y} ×ˢ {z'} := by simp
    rw [Kernel.parallelComp_apply, h1, measureReal_prod_prod, Kernel.id_apply]
    congr 1
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
    split_ifs with hz <;> simp [hz]
  simp only [Prod.mk.injEq]
  rw [e1, e3]
  split_ifs with hz
  · subst hz
    rw [mul_one, mul_right_comm, ← h.measureReal_eq hX hY, ← e2]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; tauto
  · rw [mul_zero, mul_zero]
    have : {ω | (X ω = x ∧ Z ω = z) ∧ Y ω = y ∧ Z ω = z'} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, _, h2⟩; exact hz (h1.symm.trans h2)
    rw [this, measureReal_empty]

end Countable

end ProbabilityTheory
