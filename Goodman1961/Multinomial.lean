module

public import NetworkScience.ForMathlib.Probability.PoissonSplitting
public import Goodman1961.Basic.Probability.DiscreteCondDistrib

/-!
# Multinomial counts: thinning, and second moments

Let `N` be the counts of `M` independent draws from a law `ν` on `Option J` that gives `J` the total
mass `r`; the count of the cell `none` is what is missing to `M`.

* `hasLaw_sum_multinomialMeasure`: the total `X` of the counts of the cells in `J` has the law
  `Bin(M, r)`.
* `hasCondDistrib_multinomialMeasure`: given `X`, the counts of the cells in `J` are those of `X`
  independent draws from the normalized law on `J`, whatever `M` is.
* `multinomialMeasure_real_counts`: the joint law of the counts of the cells in `J`, with the
  multinomial coefficient written as a quotient of factorials.
* `covariance_multinomialMeasure`: the covariance of the counts of two cells.
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped Finset Nat

namespace ProbabilityTheory

section Thinning

variable {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace (Option J)] [MeasurableSingletonClass (Option J)]

/-- The kernel that gives, for each `x`, the counts of `x` independent draws from `ρ`. -/
noncomputable def multinomialKernel (ρ : Measure J) : Kernel ℕ (J → ℕ) where
  toFun x := multinomialMeasure x ρ
  measurable' := .of_discrete

instance (ρ : Measure J) [IsProbabilityMeasure ρ] : IsMarkovKernel (multinomialKernel ρ) :=
  ⟨fun x => by change IsProbabilityMeasure (multinomialMeasure x ρ); infer_instance⟩

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- The number of the `M` independent draws that fall in `J` is binomial. -/
theorem hasLaw_sum_multinomialMeasure (M : ℕ) (ν : Measure (Option J)) [IsProbabilityMeasure ν]
    {r : I} (hr : ν.real {none}ᶜ = r) :
    HasLaw (fun c : Option J → ℕ => ∑ j, c (some j)) Bin(M, r) (multinomialMeasure M ν) := by
  have hc : Measurable (countVec : (Fin M → Option J) → Option J → ℕ) := measurable_of_countable _
  have hind : iIndepFun (fun (m : Fin M) (f : Fin M → Option J) => f m ≠ none)
      (Measure.pi fun _ => ν) :=
    (iIndepFun_pi (X := fun (_ : Fin M) (a : Option J) => a) (μ := fun _ => ν)
      fun _ => aemeasurable_id).comp (fun _ a => a ≠ none) fun _ => .of_discrete
  have h := hasLaw_ncard_of_iIndepFun hind (fun m => (Measurable.of_discrete
    (f := fun a : Option J => a ≠ none)).comp (measurable_pi_apply m)) (r := r) fun m => by
      have := (measurePreserving_eval (fun _ : Fin M => ν) m).measureReal_preimage
        (s := ({none}ᶜ : Set (Option J)))
        (MeasurableSet.of_discrete (α := Option J)).nullMeasurableSet
      exact this.trans hr
  rw [Fintype.card_fin] at h
  refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
  rw [multinomialMeasure, Measure.map_map (measurable_of_countable _) hc, ← h.map_eq]
  congr 1
  ext f
  have h1 : #(Finset.univ.filter fun m => f m ≠ none) =
      ∑ j : J, #(Finset.univ.filter fun m => f m = some j) := by
    have h2 : (Finset.univ.filter fun m => f m ≠ none) =
        Finset.univ.biUnion fun j : J => Finset.univ.filter fun m => f m = some j := by
      ext m; simp [Option.ne_none_iff_exists']
    rw [h2, Finset.card_biUnion]
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun m hm hm' => hij ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hm'
    exact Option.some_injective _ (hm.symm.trans hm')
  simp only [Function.comp, countVec]
  rw [← h1, ← Set.ncard_coe_finset]
  congr 1; ext m; simp

/-- The counts of the values in `J` of `M` draws from a law on `Option J`, given their total `X`,
are those of `X` independent draws from the normalized law `ρ` on `J`. -/
theorem hasCondDistrib_multinomialMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Option J → ℕ} {M : ℕ} {ν : Measure (Option J)}
    [IsProbabilityMeasure ν] {ρ : Measure J} [IsProbabilityMeasure ρ] {r : I} (hNm : Measurable N)
    (hN : HasLaw N (multinomialMeasure M ν) P) (hν : ∀ j, ν.real {some j} = r * ρ.real {j}) :
    HasCondDistrib (fun ω j => N ω (some j)) (fun ω => ∑ j, N ω (some j))
      (multinomialKernel ρ) P := by
  have hνn : ν.real {none} = 1 - r := by
    have h1 : ∑ a : Option J, ν.real {a} = 1 := by
      rw [sum_measureReal_singleton]; simp
    rw [Fintype.sum_option] at h1
    simp_rw [hν, ← Finset.mul_sum] at h1
    have h2 : ∑ j : J, ρ.real {j} = 1 := by rw [sum_measureReal_singleton]; simp
    rw [h2] at h1; linarith
  have hX (x : ℕ) : P.real {ω | ∑ j, N ω (some j) = x} =
      M.choose x * (r : ℝ) ^ x * (1 - r) ^ (M - x) := by
    have h1 := (hasLaw_sum_multinomialMeasure M ν (r := r) (by
      rw [probReal_compl_eq_one_sub (measurableSet_singleton _), hνn]; ring)).comp hN
    exact (h1.measureReal_eq (p := fun y => y = x) (measurableSet_singleton x)).trans
      (binomial_real_singleton _ _ _)
  refine hasCondDistrib_of_singleton (by fun_prop) (by fun_prop) fun x a => ?_
  change _ = _ * (multinomialMeasure x ρ).real {a}
  rw [hX, multinomialMeasure_real_singleton]
  by_cases hxa : ∑ j, a j = x
  swap
  · rw [ite_eq_right hxa, mul_zero]
    have : {ω | ∑ j, N ω (some j) = x ∧ (fun j => N ω (some j)) = a} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro h rfl; exact hxa h
    rw [this, measureReal_empty]
  rw [ite_eq_left hxa]
  by_cases hxM : x ≤ M
  · have hset : {ω | ∑ j, N ω (some j) = x ∧ (fun j => N ω (some j)) = a} =ᵐ[P]
        {ω | N ω = fun o => o.elim (M - x) a} := by
      have hae : ∀ᵐ ω ∂P, ∑ o, N ω o = M := by
        have : ∀ᵐ c ∂multinomialMeasure M ν, ∑ o, c o = M := by
          rw [multinomialMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
            (Set.to_countable _).measurableSet]
          refine .of_forall fun f => ?_
          simp only [countVec]
          rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
          simp
        exact (hN.ae_iff (p := fun c : Option J → ℕ => ∑ o, c o = M) (by fun_prop)).2 this
      filter_upwards [hae] with ω hω
      rw [Fintype.sum_option] at hω
      refine ⟨?_, ?_⟩
      · rintro ⟨h1, h2⟩
        funext o
        rcases o with _ | j
        · change N ω none = M - x
          have : ∑ j, N ω (some j) = x := h1
          omega
        · exact congrFun h2 j
      · intro h
        have h' : N ω = fun o => o.elim (M - x) a := h
        refine ⟨?_, ?_⟩
        · rw [h']; exact hxa
        · rw [h']; rfl
    rw [measureReal_congr hset]
    have h3 := hN.measureReal_eq (p := fun c => c = fun o => o.elim (M - x) a)
      (measurableSet_singleton _)
    refine h3.trans ?_
    change (multinomialMeasure M ν).real {fun o => o.elim (M - x) a} = _
    rw [multinomialMeasure_real_singleton, ite_eq_left (by
      rw [Fintype.sum_option]; simp only [Option.elim_none, Option.elim_some, hxa]; omega),
      Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, hν, hνn, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hxa]
    have hmul : (Nat.multinomial Finset.univ (fun o : Option J => o.elim (M - x) a) : ℝ) =
        M.choose x * Nat.multinomial Finset.univ a := by
      have h4 : (Finset.univ : Finset (Option J)) = Finset.cons none (Finset.univ.map .some)
          (by simp) := by ext o; cases o <;> simp
      rw [h4, Nat.multinomial_cons]
      simp only [Option.elim_none, Finset.sum_map, Function.Embedding.some_apply, Option.elim_some,
        hxa]
      rw [show M - x + x = M by omega, Nat.choose_symm hxM]
      push_cast
      congr 2
      simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map, Function.Embedding.some_apply,
        Option.elim_some]
    rw [hmul]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ measureReal_nonneg
    have hsub : {ω | ∑ j, N ω (some j) = x ∧ (fun j => N ω (some j)) = a} ⊆
        {ω | ∑ j, N ω (some j) = x} := fun ω h => h.1
    refine (measureReal_mono hsub).trans ?_
    rw [hX, Nat.choose_eq_zero_of_lt (by omega)]; simp

end Thinning

section Counts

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
    Fintype.prod_option, Nat.multinomial, hsum,
      Nat.cast_div (hsum ▸ Nat.prod_factorial_dvd_factorial_sum _ _)
      (by exact_mod_cast (Finset.prod_pos fun o _ => (b o).factorial_pos).ne'), Fintype.prod_option]
  simp only [hb, Option.elim_none, Option.elim_some]
  push_cast
  ring

/-- The covariance of the counts of two cells of `M` independent draws from `ν`: the sum over the
draws of the covariances of the indicators of the cells. -/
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

end Counts

end ProbabilityTheory
