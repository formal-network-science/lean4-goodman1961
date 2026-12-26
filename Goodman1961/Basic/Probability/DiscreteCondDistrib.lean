module

public import Mathlib.Probability.HasCondDistrib
public import NetworkScience.ForMathlib.Probability.PoissonSplitting
public import Goodman1961.Basic.Probability.BernoulliSet

/-!
# Conditional laws on countable spaces, and thinning of multinomial counts

* `hasCondDistrib_of_singleton`: on countable spaces, a kernel is the conditional law of `Y` given `X`
  as soon as `P(X = x, Y = y) = P(X = x) κ(x){y}`.
* `hasCondDistrib_multinomialMeasure`: let `N` be the counts of `M` independent draws from a law `ν`
  on `Option J` that gives `J` the total mass `r`. Given their total `X`, the counts of the values in
  `J` are those of `X` independent draws from the normalized law on `J`, whatever `M` is. The total
  `X` has the law `Bin(M, r)` (`hasLaw_sum_multinomialMeasure`).
* `HasCondDistrib.prodMk_of_indepFun`: a variable that is independent of the pair `(X, Y)` can be added to
  both sides of the conditional law of `Y` given `X`.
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

/-- If `Z` is independent of `(X, Y)`, the conditional law of `(Y, Z)` given `(X, Z)` is the product of
that of `Y` given `X` and of the point mass at `Z`. -/
lemma HasCondDistrib.prodMk_of_indepFun {𝓩 : Type*} {m𝓩 : MeasurableSpace 𝓩} [Countable 𝓩]
    [MeasurableSingletonClass 𝓩] {Z : Ω → 𝓩} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (h : HasCondDistrib Y X κ P)
    (hi : IndepFun (fun ω => (X ω, Y ω)) Z P) :
    HasCondDistrib (fun ω => (Y ω, Z ω)) (fun ω => (X ω, Z ω)) (κ ∥ₖ (Kernel.id : Kernel 𝓩 𝓩)) P := by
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

/-- The counts of the values in `J` of `M` draws from a law on `Option J`, given their total `X`, are
those of `X` independent draws from the normalized law `ρ` on `J`. -/
theorem hasCondDistrib_multinomialMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Option J → ℕ} {M : ℕ} {ν : Measure (Option J)}
    [IsProbabilityMeasure ν] {ρ : Measure J} [IsProbabilityMeasure ρ] {r : I} (hNm : Measurable N)
    (hN : HasLaw N (multinomialMeasure M ν) P) (hν : ∀ j, ν.real {some j} = r * ρ.real {j}) :
    HasCondDistrib (fun ω j => N ω (some j)) (fun ω => ∑ j, N ω (some j)) (multinomialKernel ρ) P := by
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

end ProbabilityTheory
