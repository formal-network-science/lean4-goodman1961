module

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
* its traces on the blocks of a partition, or on pairwise disjoint sets, are independent, and its
  trace on `B` has the law `setBer(B, p)`;
* the set of the indices of independent events of probability `r` has the law `setBer(univ, r)`, so
  the number of those that occur has the law `Bin(n, r)`;
* the variance of a binomial variable.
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

/-- The trace on `B` of a Bernoulli random set is a Bernoulli random subset of `B`. -/
lemma hasLaw_inter_setBernoulli (B : Set V) (p : I) :
    HasLaw (fun S : Set V => S ∩ B) setBer(B, p) setBer(univ, p) where
  aemeasurable := by
    refine (measurable_set_iff.2 fun i => ?_).aemeasurable
    simp only [mem_inter_iff]
    exact (measurable_set_mem i).and measurable_const
  map_eq := by
    have hm : Measurable fun S : Set V => S ∩ B := by
      refine measurable_set_iff.2 fun i => ?_
      simp only [mem_inter_iff]
      exact (measurable_set_mem i).and measurable_const
    have hs : Measurable fun q : V → Prop => {i | q i} :=
      measurable_set_iff.2 fun i => measurable_pi_apply i
    rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map hm hs]
    have : (fun S : Set V => S ∩ B) ∘ (fun q : V → Prop => {i | q i}) =
        (fun q : V → Prop => {i | q i}) ∘ fun q i => q i ∧ i ∈ B := by
      ext q i; simp
    rw [this, ← Measure.map_map hs (by fun_prop)]
    congr 1
    rw [Measure.infinitePi_map_pi (f := fun i (a : Prop) => a ∧ i ∈ B) _ (fun i => by fun_prop)]
    congr 1
    ext1 i
    rw [bernoulliMeasure_def, bernoulliMeasure_def, Measure.map_add _ _ (by fun_prop),
      Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
      Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
    simp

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

/-- The traces of a Bernoulli random set on the blocks of a partition are independent. -/
lemma iIndepFun_inter_fiber [Finite V] {ι : Type*} [Fintype ι] (l : V → ι) (p : I) :
    iIndepFun (fun i (S : Set V) => S ∩ l ⁻¹' {i}) setBer(univ, p) := by
  classical
  have := Fintype.ofFinite V
  rw [iIndepFun_iff_hasLaw_pi_pi fun i => hasLaw_inter_setBernoulli (l ⁻¹' {i}) p]
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  refine Measure.ext_of_measureReal_singleton fun T => ?_
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton _),
    measureReal_def (Measure.pi _),
    Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  by_cases hT : ∀ i, T i ⊆ l ⁻¹' {i}
  · have hpre : (fun S : Set V => fun i => S ∩ l ⁻¹' {i}) ⁻¹' {T} = {⋃ i, T i} := by
      ext S
      simp only [mem_preimage, mem_singleton_iff, funext_iff]
      constructor
      · intro h
        ext v
        simp only [mem_iUnion, ← h, mem_inter_iff, mem_preimage, mem_singleton_iff]
        simp
      · rintro rfl i
        ext v
        simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨⟨j, hj⟩, hv⟩
          have := hT j hj
          simp only [mem_preimage, mem_singleton_iff] at this
          rwa [← hv, this]
        · exact fun h => ⟨⟨i, h⟩, hT i h⟩
    rw [hpre, setBernoulli_real_singleton p (subset_univ _) finite_univ]
    have h1 (i : ι) := setBernoulli_real_singleton p (hT i) (toFinite _)
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
      disjoint_of_subset (hT i) (hT j) (Disjoint.preimage _ (by simpa using hij))
    have hd' : Pairwise (Function.onFun Disjoint fun i => l ⁻¹' {i} \ T i) := fun i j hij =>
      disjoint_of_subset sdiff_subset sdiff_subset (Disjoint.preimage _ (by simpa using hij))
    have e1 : (⋃ i, T i).ncard = ∑ i, (T i).ncard := by
      rw [ncard_iUnion_of_finite (fun i => toFinite _) hd, finsum_eq_sum_of_fintype]
    have e2 : univ \ (⋃ i, T i) = ⋃ i, l ⁻¹' {i} \ T i := by
      ext v
      simp only [mem_sdiff, mem_univ, true_and, mem_iUnion, not_exists, mem_preimage,
        mem_singleton_iff]
      constructor
      · exact fun h => ⟨l v, rfl, h _⟩
      · rintro ⟨i, hi, hv⟩ j hj
        have := hT j hj
        simp only [mem_preimage, mem_singleton_iff] at this
        exact hv (by rwa [← hi, this])
    rw [e1, e2, ncard_iUnion_of_finite (fun i => toFinite _) hd', finsum_eq_sum_of_fintype]
  · push Not at hT
    obtain ⟨i, hi⟩ := hT
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · have : (fun S : Set V => fun i => S ∩ l ⁻¹' {i}) ⁻¹' {T} = ∅ := by
        ext S
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro rfl
        exact hi inter_subset_right
      rw [this, measureReal_empty]
    · rw [measureReal_def, setBernoulli_singleton_of_not_subset p hi, ENNReal.toReal_zero]

/-- Functions of the traces of a Bernoulli random set on pairwise disjoint sets `B i`, and of its
trace on the rest, are independent. -/
lemma iIndepFun_inter_option [Finite V] {ι : Type*} [Fintype ι] {B : ι → Set V}
    (hB : Pairwise (Function.onFun Disjoint B)) (p : I) :
    iIndepFun (fun (i : Option ι) (S : Set V) => S ∩ i.elim (⋃ j, B j)ᶜ B) setBer(univ, p) := by
  classical
  let l : V → Option ι := fun v => if h : ∃ i, v ∈ B i then some h.choose else none
  have hl : ∀ i : Option ι, l ⁻¹' {i} = i.elim (⋃ j, B j)ᶜ B := by
    rintro (_ | i)
    · ext v
      by_cases h : ∃ i, v ∈ B i <;> simp [l, h]; simpa using h
    · ext v
      by_cases h : ∃ i, v ∈ B i
      · simp only [mem_preimage, l, h, dite_true, mem_singleton_iff, Option.some.injEq,
          Option.elim_some]
        constructor
        · intro e; rw [← e]; exact h.choose_spec
        · intro hv
          by_contra hne
          exact (hB hne).le_bot ⟨h.choose_spec, hv⟩
      · simp only [mem_preimage, l, h, dite_false, mem_singleton_iff, reduceCtorEq,
          Option.elim_some, false_iff]
        exact fun hv => h ⟨i, hv⟩
  have := iIndepFun_inter_fiber l p
  simpa only [hl] using this

/-- The traces of a Bernoulli random set on pairwise disjoint sets are independent. -/
lemma iIndepFun_inter [Finite V] {ι : Type*} [Finite ι] {B : ι → Set V}
    (hB : Pairwise (Function.onFun Disjoint B)) (p : I) :
    iIndepFun (fun i (S : Set V) => S ∩ B i) setBer(univ, p) := by
  have := Fintype.ofFinite ι
  exact (iIndepFun_inter_option hB p).precomp (Option.some_injective ι)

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

/-- Each element is in a Bernoulli random set with probability `p`. -/
lemma setBernoulli_real_mem [Finite V] (i : V) (p : I) :
    setBer(univ, p).real {S : Set V | i ∈ S} = p := by
  classical
  have h := hasLaw_ncard_inter ({i} : Finset V) p
  have h1 := h.measureReal_eq (p := fun m => m = 1) (measurableSet_singleton 1)
  have h2 : {S : Set V | ((({i} : Finset V) : Set V) ∩ S).ncard = 1} = {S | i ∈ S} := by
    ext S
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h2] at h1
  rw [h1]
  simp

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

/-- The variance of a binomial variable. -/
lemma variance_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {n : ℕ}
    (hX : HasLaw X Bin(ℝ, n, p) P) : Var[X; P] = n * p * (1 - p) := by
  classical
  have hY : HasLaw (fun S : Set (Fin n) => ((S.ncard : ℕ) : ℝ)) Bin(ℝ, n, p)
      setBer((univ : Set (Fin n)), p) := by
    have h := hasLaw_ncard_inter (Finset.univ : Finset (Fin n)) p
    simp only [Finset.coe_univ, univ_inter, Finset.card_univ, Fintype.card_fin] at h
    exact (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (P := Bin(n, p)) (by fun_prop)).comp h
  rw [hX.variance_eq, ← hY.variance_eq]
  have hsum : (fun S : Set (Fin n) => ((S.ncard : ℕ) : ℝ)) =
      ∑ i, {S : Set (Fin n) | i ∈ S}.indicator 1 := by
    ext S
    simp [Finset.sum_apply, ncard_eq_toFinset_card', indicator_apply, Set.toFinset]
  have hind : iIndepFun (fun i (S : Set (Fin n)) => S ∩ {i}) setBer(univ, p) :=
    iIndepFun_inter (fun i j hij => by simpa [Function.onFun] using hij) p
  rw [hsum, IndepFun.variance_sum (fun i _ => memLp_two_of_finite _)]
  · simp_rw [variance_indicator_one (MeasurableSet.of_discrete), setBernoulli_real_mem]
    simp [mul_assoc]
  · intro i _ j _ hij
    have h := (hind.indepFun hij).comp (φ := {S | i ∈ S}.indicator (1 : Set (Fin n) → ℝ))
      (ψ := {S | j ∈ S}.indicator (1 : Set (Fin n) → ℝ)) .of_discrete .of_discrete
    have e (l : Fin n) : {S | l ∈ S}.indicator (1 : Set (Fin n) → ℝ) ∘ (fun S => S ∩ {l}) =
        {S | l ∈ S}.indicator 1 := by
      ext S; simp [indicator_apply]
    rwa [e, e] at h

/-- The expectation of a product of functions of the numbers of elements of pairwise disjoint sets
in a Bernoulli random set. -/
lemma integral_prod_ncard_inter [Fintype V] {ι : Type*} [Fintype ι] {B : ι → Finset V}
    (hB : Pairwise (Function.onFun Disjoint B)) (f : ι → ℕ → ℝ) :
    ∫ S, ∏ i, f i ((B i : Set V) ∩ S).ncard ∂setBer(Set.univ, p) =
      ∏ i, ∫ x, f i x ∂Bin(#(B i), p) := by
  have hB' : Pairwise (Function.onFun Disjoint fun i => (B i : Set V)) := fun i j hij =>
    Finset.disjoint_coe.2 (hB hij)
  have h := (iIndepFun_inter hB' p).integral_fun_prod_comp (f := fun i T => f i T.ncard)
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
  have h := (iIndepFun_inter (B := fun l : R => B l.1) (fun l m hlm => hB l.1 l.2 m.1 m.2
    fun e => hlm (Subtype.ext e)) p).indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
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
