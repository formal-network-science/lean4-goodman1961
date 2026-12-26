module

public import Goodman1961.Basic.Probability.BernoulliSet
public import Goodman1961.Basic.Probability.DiscreteCondDistrib

/-!
# The multinomial law with the draws of one cell left out

For `M` independent draws from a law on `Option J`, the joint law of the counts of the cells in `J`:
the count of the cell `none` is what is missing to `M`. The second moments of the counts.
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

/-- The covariance of the counts of two cells of `M` independent draws from `ν`: the sum over the draws
of the covariances of the indicators of the cells. -/
lemma covariance_multinomialMeasure {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (M : ℕ) (ν : Measure T) [IsProbabilityMeasure ν] (a b : T) :
    cov[fun c => (c a : ℝ), fun c => (c b : ℝ); multinomialMeasure M ν] =
      M * ((if a = b then ν.real {a} else 0) - ν.real {a} * ν.real {b}) := by
  classical
  have hcell (a : T) (m : Fin M) : (Measure.pi fun _ : Fin M => ν).real {f | f m = a} =
      ν.real {a} :=
    (measurePreserving_eval (fun _ : Fin M => ν) m).measureReal_preimage
      (measurableSet_singleton a).nullMeasurableSet
  have hcount (a : T) (f : Fin M → T) :
      (countVec f a : ℝ) = ∑ m, {f : Fin M → T | f m = a}.indicator 1 f := by
    simp [countVec, Set.indicator_apply]
  have hE (a : T) (m : Fin M) : MeasurableSet {f : Fin M → T | f m = a} :=
    (Set.to_countable _).measurableSet
  have hL (a : T) (m : Fin M) :
      MemLp ({f : Fin M → T | f m = a}.indicator (1 : (Fin M → T) → ℝ)) 2 (Measure.pi fun _ => ν) :=
    memLp_indicator_const 2 (hE a m).nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top _ _))
  rw [multinomialMeasure, covariance_map_fun (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aemeasurable]
  simp_rw [hcount]
  rw [covariance_fun_sum_fun_sum (hL a) (hL b)]
  have hterm (m m' : Fin M) : cov[{f : Fin M → T | f m = a}.indicator 1,
      {f : Fin M → T | f m' = b}.indicator (1 : (Fin M → T) → ℝ); Measure.pi fun _ => ν] =
      if m = m' then (if a = b then ν.real {a} else 0) - ν.real {a} * ν.real {b} else 0 := by
    split_ifs with hm hab
    · subst hm hab
      rw [covariance_indicator_one (hE a m) (hE a m), Set.inter_self, hcell]
    · subst hm
      have h0 : {f : Fin M → T | f m = a} ∩ {f | f m = b} = ∅ := by
        ext f
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact hab (h1.symm.trans h2)
      rw [covariance_indicator_one (hE a m) (hE b m), h0, measureReal_empty, hcell, hcell]
    · have hi : IndepFun (fun f : Fin M → T => f m) (fun f => f m') (Measure.pi fun _ => ν) :=
        (iIndepFun_pi (X := fun (_ : Fin M) (a : T) => a) (μ := fun _ => ν)
          fun _ => aemeasurable_id).indepFun hm
      have h1 := hi.comp (measurable_of_countable (({a} : Set T).indicator (1 : T → ℝ)))
        (measurable_of_countable (({b} : Set T).indicator (1 : T → ℝ)))
      exact h1.covariance_eq_zero (hL a m) (hL b m')
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end ProbabilityTheory
