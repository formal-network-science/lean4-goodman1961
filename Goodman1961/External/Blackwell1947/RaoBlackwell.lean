module

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Blackwell (1947): conditional expectation given a sufficient statistic

D. Blackwell, *Conditional expectation and unbiased sequential estimation*, Ann. Math. Statist. 18
(1947), 105–110.

If `u` is a sufficient statistic for a parameter and `t` an unbiased estimator of a function of it,
then `E(t | u)`, which does not depend on the parameter, is an unbiased estimator of the same
function, and its variance is no larger than that of `t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace External.Blackwell1947

variable {Ω 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  [StandardBorelSpace 𝓨] [Nonempty 𝓨] {P : Measure Ω} [IsProbabilityMeasure P]
  {u : Ω → 𝓧} {D : Ω → 𝓨} {κ : Kernel 𝓧 𝓨} [IsMarkovKernel κ] {t : 𝓨 → ℝ}

/-- The conditional expectation of `t(D)` given `u`, when `κ` is the conditional law of the data `D`
given `u`. -/
lemma condExp_ae_eq (hu : Measurable u) (hD : HasCondDistrib D u κ P) (ht : StronglyMeasurable t)
    (hi : Integrable (fun ω => t (D ω)) P) :
    P[fun ω => t (D ω) | m𝓧.comap u] =ᵐ[P] fun ω => ∫ y, t y ∂κ (u ω) := by
  have hDm : AEMeasurable D P := hD.aemeasurable_snd
  have h1 := condExp_ae_eq_integral_condDistrib hu hDm ht hi
  have h2 : condDistrib D u P =ᵐ[P.map u] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hu.aemeasurable hDm hD.map_eq
  have h3 := ae_of_ae_map hu.aemeasurable h2
  filter_upwards [h1, h3] with ω hω hω'
  rw [hω, hω']

/-- **Blackwell's theorem** (`blackwell1947:sufficient`), unbiasedness. If the conditional law `κ`
of the data `D` given the statistic `u` is the same for all the distributions `P` considered (`u` is
sufficient), then `x ↦ ∫ t dκ(x)` is one function for all of them, and as an estimator based on `u`
it has the expectation of `t`. As in the source (p. 106), this is because a conditional expectation
has the expectation of the variable. -/
theorem integral_condExp_eq (hu : Measurable u) (hD : HasCondDistrib D u κ P)
    (ht : StronglyMeasurable t) (hi : Integrable (fun ω => t (D ω)) P) :
    ∫ ω, (∫ y, t y ∂κ (u ω)) ∂P = ∫ ω, t (D ω) ∂P :=
  (integral_congr_ae (condExp_ae_eq hu hD ht hi)).symm.trans
    (integral_condExp (f := fun ω => t (D ω)) hu.comap_le)

/-- **Blackwell's theorem** (`blackwell1947:sufficient`), variance. The estimator `x ↦ ∫ t dκ(x)`
based on the sufficient statistic `u` has a variance no larger than that of `t`. The proof is that
of Theorem 2 of the source (p. 106): the variance of `t` is the variance of its conditional
expectation plus the expected square of the difference of the two. -/
theorem variance_condExp_le (hu : Measurable u) (hD : HasCondDistrib D u κ P)
    (ht : StronglyMeasurable t) (h2 : MemLp (fun ω => t (D ω)) 2 P) :
    Var[fun ω => ∫ y, t y ∂κ (u ω); P] ≤ Var[fun ω => t (D ω); P] := by
  rw [← variance_congr (condExp_ae_eq hu hD ht (h2.integrable one_le_two)),
    ← integral_condVar_add_variance_condExp hu.comap_le h2]
  refine le_add_of_nonneg_left (integral_nonneg_of_ae ?_)
  exact condExp_nonneg (.of_forall fun ω => sq_nonneg _)

end External.Blackwell1947
