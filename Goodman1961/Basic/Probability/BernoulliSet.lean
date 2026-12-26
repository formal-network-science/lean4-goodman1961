module

public import NetworkScience.ForMathlib.Probability.Binomial
public import NetworkScience.ForMathlib.Probability.SetBernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Bernoulli random subsets of a finite type

For a finite type `V`, the law `setBer(univ, p)` of the random subset of `V` that contains each
element independently with probability `p`:

* its integrals are finite sums (`integral_setBernoulli_univ`);
* the number of its elements in `B` has the law `Bin(#B, p)` (`hasLaw_ncard_inter`);
* the set of the indices of independent events of probability `r` has the law `setBer(univ, r)`, so
  the number of those that occur has the law `Bin(n, r)` (`hasLaw_ncard_of_iIndepFun`);
* covariances of functions of the random set.

The law of its trace on a set and the independence of its traces on pairwise disjoint sets hold for
any type `V` (`NetworkScience.ForMathlib.Probability.SetBernoulli`).
-/

@[expose] public section

open MeasureTheory unitInterval Set
open scoped Finset

namespace ProbabilityTheory

variable {V : Type*} {p : I}

instance [Finite V] : DiscreteMeasurableSpace (Set V) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

/-- Every function is integrable for a finite measure on a finite type. -/
lemma integrable_of_finite' {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) : Integrable f μ :=
  Integrable.of_finite

/-- Every function is in `L²` for a finite measure on a finite type. -/
lemma memLp_two_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) : MemLp f 2 μ :=
  MemLp.of_discrete

/-- Integrals over a Bernoulli random subset of a finite type are finite sums. -/
lemma integral_setBernoulli_univ [Fintype V] (p : I) (f : Set V → ℝ) :
    ∫ S, f S ∂setBer(univ, p) =
      ∑ s : Finset V, (p : ℝ) ^ #s * (1 - p) ^ (Fintype.card V - #s) * f s := by
  classical
  rw [integral_fintype (integrable_of_finite' f)]
  refine Finset.sum_bij' (fun S _ => S.toFinset) (fun s _ => (s : Set V)) (by simp) (by simp)
    (by simp) (by simp) fun S _ => ?_
  rw [setBernoulli_real_singleton p (subset_univ _) finite_univ, ncard_sdiff (subset_univ _),
    ncard_univ, Nat.card_eq_fintype_card, ncard_eq_toFinset_card', coe_toFinset, smul_eq_mul]

/-- The number of elements of `B` in a Bernoulli random set is binomial. -/
lemma hasLaw_ncard_inter [Finite V] (B : Finset V) (p : I) :
    HasLaw (fun S : Set V => ((B : Set V) ∩ S).ncard) Bin(#B, p) setBer(univ, p) := by
  have h : HasLaw (fun S : Set V => S.ncard) Bin(#B, p) setBer((B : Set V), p) :=
    { map_eq := by
        refine Measure.ext_of_measureReal_singleton fun k => ?_
        rw [map_ncard_setBernoulli_real_singleton B.finite_toSet, binomial_real_singleton,
          ncard_coe_finset] }
  have := h.comp (hasLaw_inter_setBernoulli (B : Set V) p)
  refine this.congr (.of_forall fun S => ?_)
  simp [inter_comm]

/-- The random set of the indices of independent events of probability `r` that occur is a Bernoulli
random set of parameter `r`. -/
lemma hasLaw_setOf_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {E : ι → Ω → Prop} (hE : iIndepFun E P) (hm : ∀ i, Measurable (E i)) {r : I}
    (hr : ∀ i, P.real {ω | E i ω} = r) :
    HasLaw (fun ω => {i | E i ω}) setBer(univ, r) P := by
  have := hE.isProbabilityMeasure
  have hlaw : ∀ i, HasLaw (E i) Ber(i ∈ (univ : Set ι), False, r) P := fun i =>
    { map_eq := by
        have hT : (P.map (E i)).real {True} = r := by
          rw [map_measureReal_apply (hm i) (measurableSet_singleton _), ← hr i]
          congr 1; ext ω; simp
        have : IsProbabilityMeasure (P.map (E i)) :=
          (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
        refine Measure.ext_of_measureReal_singleton fun a => ?_
        have hF : (P.map (E i)).real {False} = 1 - r := by
          have h1 : ({False} : Set Prop) = {True}ᶜ := by ext a; by_cases a <;> simp_all
          rw [h1, measureReal_compl (measurableSet_singleton _), hT]; simp
        by_cases ha : a
        · simp only [ha, hT]; simp [bernoulliMeasure_def, measureReal_def]
        · simp only [ha, hF]; simp [bernoulliMeasure_def, measureReal_def] }
  have h := hE.hasLaw_infinitePi hlaw (by fun_prop)
  have hs : Measurable fun q : ι → Prop => {i | q i} :=
    measurable_set_iff.2 fun i => measurable_pi_apply i
  refine ⟨(hs.comp (by fun_prop)).aemeasurable, ?_⟩
  rw [setBernoulli_eq_map, ← h.map_eq, Measure.map_map hs (by fun_prop)]
  rfl

/-- The number of independent events of probability `r` that occur is binomial. -/
lemma hasLaw_ncard_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {E : ι → Ω → Prop} (hE : iIndepFun E P) (hm : ∀ i, Measurable (E i)) {r : I}
    (hr : ∀ i, P.real {ω | E i ω} = r) :
    HasLaw (fun ω => {i | E i ω}.ncard) Bin(Fintype.card ι, r) P := by
  have h := hasLaw_ncard_inter (Finset.univ : Finset ι) r
  simp only [Finset.coe_univ, univ_inter, Finset.card_univ] at h
  exact h.comp (hasLaw_setOf_of_iIndepFun hE hm hr)

section Indicators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}

/-- The covariance of the indicators of two events. -/
lemma covariance_indicator_one (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator 1, B.indicator (1 : Ω → ℝ); μ] = μ.real (A ∩ B) - μ.real A * μ.real B := by
  change cov[A.indicator (fun _ => (1 : ℝ)), B.indicator (fun _ => (1 : ℝ)); μ] = _
  rw [covariance_eq_sub
    (memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top _ _)))
    (memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top _ _)))]
  have : (A.indicator fun _ => (1 : ℝ)) * (B.indicator fun _ => (1 : ℝ)) =
      (A ∩ B).indicator fun _ => (1 : ℝ) := by
    ext ω; simpa using (inter_indicator_mul (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ω).symm
  rw [this]
  exact congrArg₂ _ (integral_indicator_one (hA.inter hB))
    (congrArg₂ _ (integral_indicator_one hA) (integral_indicator_one hB))

/-- The variance of the indicator of an event. -/
lemma variance_indicator_one (hA : MeasurableSet A) :
    Var[A.indicator (1 : Ω → ℝ); μ] = μ.real A * (1 - μ.real A) := by
  rw [← covariance_self (measurable_one.indicator hA).aemeasurable, covariance_indicator_one hA hA,
    inter_self]
  ring

end Indicators

/-- The expectation of a product of functions of the numbers of elements of pairwise disjoint sets
in a Bernoulli random set. -/
lemma integral_prod_ncard_inter [Fintype V] {ι : Type*} [Fintype ι] {B : ι → Finset V}
    (hB : Pairwise (Function.onFun Disjoint B)) (f : ι → ℕ → ℝ) :
    ∫ S, ∏ i, f i ((B i : Set V) ∩ S).ncard ∂setBer(Set.univ, p) =
      ∏ i, ∫ x, f i x ∂Bin(#(B i), p) := by
  have hB' : Pairwise (Function.onFun Disjoint fun i => (B i : Set V)) := fun i j hij =>
    Finset.disjoint_coe.2 (hB hij)
  have h := (iIndepFun_inter_setBernoulli hB' p).integral_fun_prod_comp
    (f := fun i T => f i T.ncard)
    (fun _ => Measurable.of_discrete.aemeasurable)
    (fun _ => Measurable.of_discrete.aestronglyMeasurable)
  simp_rw [Set.inter_comm _ (B _ : Set V)] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ => (hasLaw_ncard_inter (B i) p).integral_comp (f := f i)
    Measurable.of_discrete.aestronglyMeasurable

/-- The covariance of two functions of a Bernoulli random set on a finite type. -/
lemma covariance_setBernoulli_eq_sub [Fintype V] (X Y : Set V → ℝ) :
    cov[X, Y; setBer(Set.univ, p)] = ∫ S, X S * Y S ∂setBer(Set.univ, p) -
      (∫ S, X S ∂setBer(Set.univ, p)) * ∫ S, Y S ∂setBer(Set.univ, p) :=
  covariance_eq_sub (memLp_two_of_finite X) (memLp_two_of_finite Y)

/-- The covariance of two sums over the same indices `i`, whose terms depend only on the traces of
the Bernoulli random set on pairwise disjoint sets `B i`, is the sum of the covariances. -/
lemma covariance_sum_of_trace [Fintype V] {ι : Type*} {R : Finset ι} {B : ι → Set V}
    (hB : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (B i) (B j)) {f g : ι → Set V → ℝ}
    (hf : ∀ i ∈ R, ∀ S, f i (S ∩ B i) = f i S) (hg : ∀ i ∈ R, ∀ S, g i (S ∩ B i) = g i S) :
    cov[fun S => ∑ i ∈ R, f i S, fun S => ∑ i ∈ R, g i S; setBer(Set.univ, p)] =
      ∑ i ∈ R, cov[f i, g i; setBer(Set.univ, p)] := by
  classical
  rw [covariance_fun_sum_fun_sum' (fun i _ => memLp_two_of_finite _)
    fun i _ => memLp_two_of_finite _]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_
  have h := (iIndepFun_inter_setBernoulli (S := fun l : R => B l.1) (fun l m hlm =>
    hB l.1 l.2 m.1 m.2 fun e => hlm (Subtype.ext e)) p).indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    fun e => hji (congrArg Subtype.val e).symm
  have h' := h.comp (φ := f i) (ψ := g j) .of_discrete .of_discrete
  have e1 : f i ∘ (fun S => S ∩ B i) = f i := funext (hf i hi)
  have e2 : g j ∘ (fun S => S ∩ B j) = g j := funext (hg j hj)
  rw [e1, e2] at h'
  exact h'.covariance_eq_zero (memLp_two_of_finite _) (memLp_two_of_finite _)

/-- The expected value over the samples of a sum over the individuals of the sample. -/
lemma integral_sum_mem [Fintype V] (f : V → ℝ) :
    ∫ S, ∑ i ∈ (S.toFinite.toFinset : Finset V), f i ∂setBer(Set.univ, p) = p * ∑ i, f i := by
  classical
  have h : ∀ S : Set V, ∑ i ∈ (S.toFinite.toFinset : Finset V), f i =
      ∑ i, {S : Set V | i ∈ S}.indicator 1 S * f i := by
    intro S
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => integrable_of_finite' _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, integral_indicator_one .of_discrete, setBernoulli_real_mem]

end ProbabilityTheory
