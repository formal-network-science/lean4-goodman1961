module

public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Set.Card

/-!
# The uniform distribution on a subset of a finite type
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The probability of `t` for the uniform distribution on `s`, as a quotient of numbers of
elements. -/
lemma uniformOn_real {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s t : Set Ω) : (uniformOn s).real t = ((s ∩ t).ncard : ℝ) / s.ncard := by
  classical
  have := Fintype.ofFinite Ω
  have h := uniformOn_apply_finset (s := s.toFinset) (t := t.toFinset)
  rw [Set.coe_toFinset, Set.coe_toFinset] at h
  rw [measureReal_def, h, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← Set.toFinset_inter, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']

end ProbabilityTheory
