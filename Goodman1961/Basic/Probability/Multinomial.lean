module

public import Goodman1961.Basic.Probability.DiscreteCondDistrib

/-!
# The multinomial law with the draws of one cell left out

For `M` independent draws from a law on `Option J`, the joint law of the counts of the cells in `J`:
the count of the cell `none` is what is missing to `M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Finset Nat

namespace ProbabilityTheory

variable {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (Option J)]
  [MeasurableSingletonClass (Option J)]

/-- The counts of `M` draws add up to `M`. -/
lemma ae_sum_multinomialMeasure (M : ℕ) (ν : Measure (Option J)) [IsProbabilityMeasure ν] :
    ∀ᵐ c ∂multinomialMeasure M ν, ∑ o, c o = M := by
  classical
  rw [multinomialMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
    (Set.to_countable _).measurableSet]
  refine .of_forall fun f => ?_
  simp only [countVec]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  simp

/-- The probability that the counts of the cells in `J` are `a`, with the multinomial coefficient
written as a quotient of factorials. -/
lemma multinomialMeasure_real_counts (M : ℕ) (ν : Measure (Option J)) [IsProbabilityMeasure ν]
    (a : J → ℕ) (ha : ∑ j, a j ≤ M) :
    (multinomialMeasure M ν).real {c | (fun j => c (some j)) = a} =
      (M ! : ℝ) / ((M - ∑ j, a j)! * ∏ j, (a j)!) *
        (ν.real {none} ^ (M - ∑ j, a j) * ∏ j, ν.real {some j} ^ a j) := by
  set b : Option J → ℕ := fun o => o.elim (M - ∑ j, a j) a with hb
  have hsum : ∑ o, b o = M := by
    rw [Fintype.sum_option]; simp only [hb, Option.elim_none, Option.elim_some]; omega
  have hset : {c : Option J → ℕ | (fun j => c (some j)) = a} =ᵐ[multinomialMeasure M ν] {b} := by
    filter_upwards [ae_sum_multinomialMeasure M ν] with c hc
    have hc : ∑ o, c o = M := hc
    rw [Fintype.sum_option] at hc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h : (fun j => c (some j)) = a := h
      change c = b
      funext o
      rcases o with _ | j
      · change c none = M - ∑ j, a j
        have h2 : ∑ j, c (some j) = ∑ j, a j := by rw [← h]
        omega
      · exact congrFun h j
    · have h : c = b := h
      change (fun j => c (some j)) = a
      rw [h]; rfl
  rw [measureReal_congr hset, multinomialMeasure_real_singleton, ite_eq_left hsum,
    Fintype.prod_option, Nat.multinomial, hsum, Nat.cast_div (hsum ▸ Nat.prod_factorial_dvd_factorial_sum _ _)
      (by exact_mod_cast (Finset.prod_pos fun o _ => (b o).factorial_pos).ne'), Fintype.prod_option]
  simp only [hb, Option.elim_none, Option.elim_some]
  push_cast
  ring

end ProbabilityTheory
