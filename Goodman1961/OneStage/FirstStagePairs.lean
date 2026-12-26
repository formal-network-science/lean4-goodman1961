module

public import Goodman1961.OneStage.KnownSize

/-!
# Section 2: mutual relationships observed with both individuals in the first stage

The estimator `M̄₁₁` also uses the mutual relationships whose two individuals are both in the first
stage. The mutual relationships are classified by the numbers `i ≤ j` of individuals who name one and
the other of their two individuals and do not enter the relationship. The variance of `M̄₁₁` is at most
that of `M̂₁₁`, and less when some relationship has `i ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

namespace Population

/-- The individuals outside `A` who name `u`. -/
def outsideNamers (A : Finset V) (u : V) : Finset V := {i | i ∉ A ∧ u ∈ P.names i}

/-- The number `M₁₁ᵢⱼ` of mutual relationships in the population where one of the individuals entering the
relationship is named by `i` individuals who do not enter the relationship and the other by `j`. -/
def pairs (i j : ℕ) : ℕ :=
  #((P.relationships 1 2).filter fun A : Finset V => ∃ u v, u ≠ v ∧ A = {u, v} ∧
    #(P.outsideNamers A u) = i ∧ #(P.outsideNamers A v) = j)

open Classical in
/-- The number `w₁₁.ᵢⱼ` of mutual relationships observed in a one stage sample, where none, one or both of
the individuals are in the sample, and where one of them is named by `i` individuals in the sample who
do not enter the relationship and the other by `j`. -/
noncomputable def observedPairs (S : Set V) (i j : ℕ) : ℕ :=
  #((P.relationships 1 2).filter fun A : Finset V => (A : Set V) ⊆ P.interviewed S 1 ∧
    ∃ u v, u ≠ v ∧ A = {u, v} ∧ ((P.outsideNamers A u : Set V) ∩ S).ncard = i ∧
      ((P.outsideNamers A v : Set V) ∩ S).ncard = j)

/-- `M₁₁ᵢ. = ∑_{j ≥ i} M₁₁ᵢⱼ`. -/
def pairsFrom (i : ℕ) : ℕ := ∑ j ∈ Finset.Icc i (Fintype.card V), P.pairs i j

/-- `M₁₁₊. = ∑_{i ≥ 1} M₁₁ᵢ.`. -/
def pairsPos : ℕ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), P.pairsFrom i

/-- `w₁₁.ᵢ. = ∑_{j ≥ i} w₁₁.ᵢⱼ`. -/
noncomputable def observedPairsFrom (S : Set V) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc i (Fintype.card V), P.observedPairs S i j

/-- `w₁₁.₊. = ∑_{i ≥ 1} w₁₁.ᵢ.`. -/
noncomputable def observedPairsPos (S : Set V) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (Fintype.card V), P.observedPairsFrom S i

end Population

/-- The estimator `M̄₁₁ = w₁₁.₀. / (1 - q ^ 2) + w₁₁.₊.`. -/
noncomputable def Mbar (p : I) (P : Population V 1) (S : Set V) : ℝ :=
  (P.observedPairsFrom S 0 : ℝ) / (1 - (1 - (p : ℝ)) ^ 2) + P.observedPairsPos S

/-- The function `V_i(a) = C(a, i) (-q / p) ^ (a - i) / p ^ i`, with `q = 1 - p`. For `a` of law
`Bin(n, p)`, its expected value is `1` if `n = i` and `0` otherwise. -/
noncomputable def indicatorEstimator (p : I) (i a : ℕ) : ℝ :=
  (a.choose i : ℝ) * (-(1 - (p : ℝ)) / p) ^ (a - i) / (p : ℝ) ^ i

/-- An estimator of `M₁₁ᵢⱼ`, `i ≤ j`. It is the sum over the mutual relationships `{u, v}` with one
individual or both in the sample of `(V_i(a) V_j(b) + V_j(a) V_i(b)) / (1 - q ^ 2)`, or of
`V_i(a) V_i(b) / (1 - q ^ 2)` when `i = j`, where `a` and `b` are the numbers of individuals in the
sample who do not enter the relationship and name `u` and `v`. The sum is written over the two
orders of `u` and `v`, with the factor `1 / 2` when `i = j`. The estimator uses only the data of a
one stage sample, and not the population size. -/
noncomputable def Mhatij (p : I) (i j : ℕ) (P : Population V 1) (S : Set V) : ℝ :=
  ∑ A ∈ (P.relationships 1 2).filter fun A : Finset V => 1 ≤ ((A : Set V) ∩ S).ncard,
    (if i = j then 1 / 2 else 1) * (∑ u ∈ A, ∑ v ∈ A.erase u,
      indicatorEstimator p i ((P.outsideNamers A u : Set V) ∩ S).ncard *
        indicatorEstimator p j ((P.outsideNamers A v : Set V) ∩ S).ncard) / (1 - (1 - (p : ℝ)) ^ 2)

section Aux

variable {P}

/-- The number of the individuals in the sample `S`, outside `A`, who name `u`. -/
private noncomputable abbrev sampledNamers (P : Population V 1) (A : Finset V) (u : V)
    (S : Set V) : ℕ :=
  ((P.outsideNamers A u : Set V) ∩ S).ncard

omit [Fintype V] in
/-- The pairs of values of a function on the two elements of `{u, v}`. -/
private lemma exists_pair_iff {c : V → ℕ} {u v : V} (huv : u ≠ v) {i j : ℕ} :
    (∃ u' v', u' ≠ v' ∧ ({u, v} : Finset V) = {u', v'} ∧ c u' = i ∧ c v' = j) ↔
      (c u = i ∧ c v = j) ∨ (c v = i ∧ c u = j) := by
  constructor
  · rintro ⟨u', v', h, e, rfl, rfl⟩
    have hu : u' ∈ ({u, v} : Finset V) := by rw [e]; simp
    have hv : v' ∈ ({u, v} : Finset V) := by rw [e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨u, v, huv, rfl, rfl, rfl⟩
    · exact ⟨v, u, huv.symm, Finset.pair_comm _ _, rfl, rfl⟩

omit [Fintype V] in
/-- The two elements of a pair, in the order of the values of a function. -/
private lemma exists_ordered_pair (c : V → ℕ) {A : Finset V} (hA : #A = 2) :
    ∃ u v, u ≠ v ∧ c u ≤ c v ∧ A = {u, v} := by
  obtain ⟨u, v, huv, e⟩ := Finset.card_eq_two.1 hA
  rcases le_total (c u) (c v) with h | h
  · exact ⟨u, v, huv, h, e⟩
  · exact ⟨v, u, huv.symm, h, e.trans (Finset.pair_comm _ _)⟩

/-- Let `T i j` be the number of pairs `A` in `R` for which a function `c A` takes the values `i`
and `j` on the two elements of `A`. A sum over `i ≤ j` with the weights `T i j` is a sum over the
pairs. -/
private lemma sum_sum_pairs {R : Finset (Finset V)} (hR : ∀ A ∈ R, #A = 2) {N : ℕ}
    {c : Finset V → V → ℕ} (hc : ∀ A u, c A u ≤ N) {T : ℕ → ℕ → ℕ}
    (hT : ∀ i j, T i j = #(R.filter fun A => ∃ u v, u ≠ v ∧ A = {u, v} ∧ c A u = i ∧ c A v = j))
    (J : Finset ℕ) (φ : ℕ → ℕ → ℝ) (G : Finset V → ℝ)
    (hG : ∀ A ∈ R, ∀ u v, u ≠ v → A = {u, v} → c A u ≤ c A v →
      G A = if c A u ∈ J then φ (c A u) (c A v) else 0) :
    ∑ i ∈ J, ∑ j ∈ Finset.Icc i N, (T i j : ℝ) * φ i j = ∑ A ∈ R, G A := by
  have h1 : ∀ i j, (T i j : ℝ) * φ i j =
      ∑ A ∈ R, if ∃ u v, u ≠ v ∧ A = {u, v} ∧ c A u = i ∧ c A v = j then φ i j else 0 := by
    intro i j
    rw [hT, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨u, v, huv, hle, e⟩ := exists_ordered_pair (c A) (hR A hA)
  rw [hG A hA u v huv e hle]
  have h2 : ∀ i ∈ J, ∑ j ∈ Finset.Icc i N,
      (if ∃ u v, u ≠ v ∧ A = {u, v} ∧ c A u = i ∧ c A v = j then φ i j else 0) =
        if i = c A u then φ (c A u) (c A v) else 0 := by
    intro i _
    have h3 : ∀ j ∈ Finset.Icc i N,
        (if ∃ u v, u ≠ v ∧ A = {u, v} ∧ c A u = i ∧ c A v = j then φ i j else 0) =
          if j = c A v then (if i = c A u then φ (c A u) (c A v) else 0) else 0 := by
      intro j hj
      have hij := (Finset.mem_Icc.1 hj).1
      have h4 : (∃ u v, u ≠ v ∧ A = {u, v} ∧ c A u = i ∧ c A v = j) ↔ (j = c A v ∧ i = c A u) := by
        generalize hd : c A = d at hle
        rw [e, exists_pair_iff huv]
        omega
      rw [← ite_and]
      by_cases h5 : j = c A v ∧ i = c A u
      · rw [ite_eq_left (h4.2 h5), ite_eq_left h5, h5.1, h5.2]
      · rw [ite_eq_right (mt h4.1 h5), ite_eq_right h5]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq']
    by_cases h5 : i = c A u
    · rw [ite_eq_left (Finset.mem_Icc.2 ⟨h5 ▸ hle, hc A v⟩)]
    · rw [ite_eq_right h5, ite_self]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']

omit [DecidableEq V] in
/-- The expectation of a product of functions of the numbers of elements of pairwise disjoint sets
in a Bernoulli random set. -/
private lemma integral_prod_ncard_inter {ι : Type*} [Fintype ι] {B : ι → Finset V}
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

omit [DecidableEq V] in
/-- The covariance of two functions of a Bernoulli random set on a finite type. -/
private lemma covariance_eq_integral_mul_sub (X Y : Set V → ℝ) :
    cov[X, Y; setBer(Set.univ, p)] = ∫ S, X S * Y S ∂setBer(Set.univ, p) -
      (∫ S, X S ∂setBer(Set.univ, p)) * ∫ S, Y S ∂setBer(Set.univ, p) :=
  covariance_eq_sub (memLp_two_of_finite X) (memLp_two_of_finite Y)

omit [DecidableEq V] in
/-- The covariance of two sums over the same indices `i`, whose terms depend only on the traces of
the Bernoulli random set on pairwise disjoint sets `B i`, is the sum of the covariances. -/
private lemma covariance_sum_of_trace {ι : Type*} {R : Finset ι} {B : ι → Set V}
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

omit [Fintype V] [DecidableEq V] in
/-- An individual names one individual. -/
private lemma eq_of_mem_names {i u v : V} (hu : u ∈ P.names i) (hv : v ∈ P.names i) : u = v :=
  Finset.card_le_one.1 (P.card_names i).le u hu v hv

/-- The individuals who name a member of `A`. -/
private def namers (P : Population V 1) (A : Finset V) : Finset V :=
  Finset.univ.filter fun i => ∃ u ∈ A, u ∈ P.names i

private lemma mem_namers {A : Finset V} {i : V} : i ∈ namers P A ↔ ∃ u ∈ A, u ∈ P.names i := by
  simp [namers]

private lemma mem_outsideNamers {A : Finset V} {u i : V} :
    i ∈ P.outsideNamers A u ↔ i ∉ A ∧ u ∈ P.names i := by
  simp [Population.outsideNamers]

/-- The members of a mutual relationship name a member of it. -/
private lemma subset_namers {A : Finset V} (hA : A ∈ P.relationships 1 2) : A ⊆ namers P A := by
  intro i hi
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (P.card_names i ▸ one_pos)
  exact mem_namers.2
    ⟨u, (Population.mem_relationships.1 hA).2.names_subset le_rfl hi hu, hu⟩

private lemma outsideNamers_subset_namers {A : Finset V} {u : V} (hu : u ∈ A) :
    P.outsideNamers A u ⊆ namers P A := fun _ hi =>
  mem_namers.2 ⟨u, hu, (mem_outsideNamers.1 hi).2⟩

/-- The sets of those who name a member of one or another mutual relationship are disjoint. -/
private lemma disjoint_namers {A B : Finset V} (hA : A ∈ P.relationships 1 2)
    (hB : B ∈ P.relationships 1 2) (hAB : A ≠ B) : Disjoint (namers P A) (namers P B) := by
  refine Finset.disjoint_left.2 fun i hiA hiB => ?_
  obtain ⟨u, huA, hu⟩ := mem_namers.1 hiA
  obtain ⟨v, hvB, hv⟩ := mem_namers.1 hiB
  exact hAB (Population.eq_of_mem_relationships hA hB huA (eq_of_mem_names hv hu ▸ hvB))

private lemma card_outsideNamers_le (A : Finset V) (u : V) :
    #(P.outsideNamers A u) ≤ Fintype.card V := Finset.card_le_univ _

private lemma sampledNamers_le (S : Set V) (A : Finset V) (u : V) :
    sampledNamers P A u S ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

private lemma card_of_mem {A : Finset V} (hA : A ∈ P.relationships 1 2) : #A = 2 :=
  (Population.mem_relationships.1 hA).1

/-- For a mutual relationship `{u, v}`, the numbers of its members in the sample, and of the others
in the sample who name `u` and `v`, are independent binomial variables. -/
private lemma integral_pair {u v : V} (huv : u ≠ v) (f g h : ℕ → ℝ) :
    ∫ S, f ((({u, v} : Finset V) : Set V) ∩ S).ncard * g (sampledNamers P {u, v} u S) *
        h (sampledNamers P {u, v} v S) ∂setBer(Set.univ, p) =
      (∫ x, f x ∂Bin(2, p)) * (∫ x, g x ∂Bin(#(P.outsideNamers {u, v} u), p)) *
        ∫ x, h x ∂Bin(#(P.outsideNamers {u, v} v), p) := by
  have h0 : ∀ w, Disjoint ({u, v} : Finset V) (P.outsideNamers {u, v} w) := fun w =>
    Finset.disjoint_left.2 fun i hi hi' => (mem_outsideNamers.1 hi').1 hi
  have h1 : Disjoint (P.outsideNamers {u, v} u) (P.outsideNamers {u, v} v) :=
    Finset.disjoint_left.2 fun i hi hi' =>
      huv (eq_of_mem_names (mem_outsideNamers.1 hi).2 (mem_outsideNamers.1 hi').2)
  have hB : Pairwise (Function.onFun Disjoint
      ![({u, v} : Finset V), P.outsideNamers {u, v} u, P.outsideNamers {u, v} v]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact h0 _
        | exact (h0 _).symm
        | exact h1
        | exact h1.symm
  have := integral_prod_ncard_inter (p := p) hB ![f, g, h]
  simpa [Fin.prod_univ_three, Finset.card_pair huv] using this

/-- The indicator of the event that both members of the pair `A` are named by individuals of the
sample `S` outside `A`. -/
private noncomputable def bothNamed (P : Population V 1) (A : Finset V) (S : Set V) : ℝ :=
  ∏ u ∈ A, (1 - 0 ^ sampledNamers P A u S)

/-- The indicator of the event that a member of the pair `A` is in the sample `S`, and that one of
the members is not named by individuals of the sample outside `A`. -/
private noncomputable def sampledNotBoth (P : Population V 1) (A : Finset V) (S : Set V) : ℝ :=
  (1 - 0 ^ ((A : Set V) ∩ S).ncard) * (1 - bothNamed P A S)

/-- The probability that both members of `A` are named by individuals of the sample outside `A`. -/
private noncomputable def bothProb (p : I) (P : Population V 1) (A : Finset V) : ℝ :=
  ∏ u ∈ A, (1 - (1 - (p : ℝ)) ^ #(P.outsideNamers A u))

private lemma one_sub_zero_pow (n : ℕ) : (1 - 0 ^ n : ℝ) = if n = 0 then 0 else 1 := by
  rw [zero_pow_eq]; split_ifs <;> simp

private lemma bothNamed_eq (A : Finset V) (S : Set V) :
    bothNamed P A S = if ∀ u ∈ A, sampledNamers P A u S ≠ 0 then 1 else 0 := by
  rw [bothNamed]
  split_ifs with h
  · exact Finset.prod_eq_one fun u hu => by rw [one_sub_zero_pow, ite_eq_right (h u hu)]
  · push Not at h
    obtain ⟨u, hu, hu0⟩ := h
    exact Finset.prod_eq_zero hu (by rw [one_sub_zero_pow, ite_eq_left hu0])

private lemma sampledNotBoth_eq (A : Finset V) (S : Set V) :
    sampledNotBoth P A S = if ((A : Set V) ∩ S).ncard ≠ 0 ∧ ∃ u ∈ A, sampledNamers P A u S = 0
      then 1 else 0 := by
  rw [sampledNotBoth, bothNamed_eq, one_sub_zero_pow]
  by_cases h1 : ((A : Set V) ∩ S).ncard = 0
  · simp [h1]
  · by_cases h2 : ∃ u ∈ A, sampledNamers P A u S = 0
    · have h3 : ¬ ∀ u ∈ A, sampledNamers P A u S ≠ 0 := by push Not; exact h2
      rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left ⟨h1, h2⟩]; norm_num
    · have h3 : ∀ u ∈ A, sampledNamers P A u S ≠ 0 := by push Not at h2; exact h2
      rw [ite_eq_right h1, ite_eq_left h3, ite_eq_right fun h => h2 h.2]; norm_num

/-- A member of a pair named by an individual of the sample is interviewed in one stage. -/
private lemma mem_interviewed_of_sampledNamers {A : Finset V} {u : V} {S : Set V}
    (h : sampledNamers P A u S ≠ 0) : u ∈ P.interviewed S 1 := by
  obtain ⟨i, hi, hiS⟩ := Set.nonempty_of_ncard_ne_zero h
  rw [P.interviewed_succ']
  exact .inr ⟨i, hiS, (mem_outsideNamers.1 hi).2⟩

/-- A mutual relationship observed in one stage has a member in the sample, if one of its members is
not named by individuals of the sample outside the relationship. -/
private lemma ncard_ne_zero_of_sampledNamers {A : Finset V} {S : Set V}
    (hAS : (A : Set V) ⊆ P.interviewed S 1) {u : V} (hu : u ∈ A) (h : sampledNamers P A u S = 0) :
    ((A : Set V) ∩ S).ncard ≠ 0 := by
  intro h0
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h0 h
  have hu1 := hAS hu
  rw [P.interviewed_succ', P.interviewed_zero] at hu1
  rcases hu1 with hu1 | ⟨i, hiS, hi⟩
  · exact Set.notMem_empty u (h0 ▸ ⟨hu, hu1⟩)
  · by_cases hiA : i ∈ A
    · exact Set.notMem_empty i (h0 ▸ ⟨hiA, hiS⟩)
    · exact Set.notMem_empty i (h ▸ ⟨mem_outsideNamers.2 ⟨hiA, hi⟩, hiS⟩)

/-- A mutual relationship with a member in the sample is observed in one stage. -/
private lemma subset_interviewed_of_ncard {A : Finset V} (hA : A ∈ P.relationships 1 2) {S : Set V}
    (h : ((A : Set V) ∩ S).ncard ≠ 0) : (A : Set V) ⊆ P.interviewed S 1 :=
  Population.subset_interviewed hA (Nat.one_le_iff_ne_zero.2 h) (.inl le_rfl)

open Classical in
/-- A sum over `i ≤ j` weighted by the numbers `w₁₁.ᵢⱼ` is a sum over the mutual relationships
observed. -/
private lemma sum_sum_observedPairs (S : Set V) (J : Finset ℕ) (φ : ℕ → ℕ → ℝ) (G : Finset V → ℝ)
    (hG : ∀ A ∈ P.relationships 1 2, (A : Set V) ⊆ P.interviewed S 1 → ∀ u v, u ≠ v → A = {u, v} →
      sampledNamers P A u S ≤ sampledNamers P A v S → G A =
        if sampledNamers P A u S ∈ J then φ (sampledNamers P A u S) (sampledNamers P A v S)
        else 0) :
    ∑ i ∈ J, ∑ j ∈ Finset.Icc i (Fintype.card V), (P.observedPairs S i j : ℝ) * φ i j =
      ∑ A ∈ P.relationships 1 2, if (A : Set V) ⊆ P.interviewed S 1 then G A else 0 := by
  rw [← Finset.sum_filter]
  refine sum_sum_pairs (c := fun A u => sampledNamers P A u S)
    (fun A hA => card_of_mem (Finset.mem_filter.1 hA).1) (fun A u => sampledNamers_le S A u)
    (fun i j => ?_) J φ G fun A hA => hG A (Finset.mem_filter.1 hA).1 (Finset.mem_filter.1 hA).2
  rw [Population.observedPairs, Finset.filter_filter]

/-- A sum over `i ≤ j` weighted by the numbers `M₁₁ᵢⱼ` is a sum over the mutual relationships. -/
private lemma sum_sum_popPairs (J : Finset ℕ) (φ : ℕ → ℕ → ℝ) (G : Finset V → ℝ)
    (hG : ∀ A ∈ P.relationships 1 2, ∀ u v, u ≠ v → A = {u, v} →
      #(P.outsideNamers A u) ≤ #(P.outsideNamers A v) → G A =
        if #(P.outsideNamers A u) ∈ J then φ #(P.outsideNamers A u) #(P.outsideNamers A v) else 0) :
    ∑ i ∈ J, ∑ j ∈ Finset.Icc i (Fintype.card V), (P.pairs i j : ℝ) * φ i j =
      ∑ A ∈ P.relationships 1 2, G A :=
  sum_sum_pairs (c := fun A u => #(P.outsideNamers A u)) (fun _ => card_of_mem)
    (fun _ _ => Finset.card_le_univ _) (fun _ _ => rfl) J φ G hG

/-- A sum over `0, …, N` is the term of `0` and the sum over `1, …, N`. -/
private lemma sum_range_eq_add {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (N + 1), f i = f 0 + ∑ i ∈ Finset.Icc 1 N, f i := by
  have h : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by ext; simp; omega
  rw [h, Finset.sum_insert (by simp)]

/-- `w₁₁.₀.` is a sum of indicators over the mutual relationships. -/
private lemma observedPairsFrom_zero_eq (S : Set V) :
    (P.observedPairsFrom S 0 : ℝ) = ∑ A ∈ P.relationships 1 2, sampledNotBoth P A S := by
  classical
  have h := sum_sum_observedPairs (P := P) S {0} (fun _ _ => 1)
    (fun A => if ∃ u ∈ A, sampledNamers P A u S = 0 then 1 else 0) (by
      rintro A - - u v - e hle
      have : (∃ w ∈ A, sampledNamers P A w S = 0) ↔ sampledNamers P A u S ∈ ({0} : Finset ℕ) := by
        generalize sampledNamers P A = c at hle ⊢
        rw [e, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
        omega
      simp only [this])
  simp only [mul_one, Finset.sum_singleton] at h
  rw [Population.observedPairsFrom, Nat.cast_sum, h]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [sampledNotBoth_eq, ← ite_and]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, u, hu, h2⟩
    exact ⟨ncard_ne_zero_of_sampledNamers h1 hu h2, u, hu, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨subset_interviewed_of_ncard hA h1, h2⟩

/-- `w₁₁.₊.` is a sum of indicators over the mutual relationships. -/
private lemma observedPairsPos_eq (S : Set V) :
    (P.observedPairsPos S : ℝ) = ∑ A ∈ P.relationships 1 2, bothNamed P A S := by
  classical
  have h := sum_sum_observedPairs (P := P) S (Finset.Icc 1 (Fintype.card V)) (fun _ _ => 1)
    (bothNamed P · S) (by
      rintro A - - u v - e hle
      have : (∀ w ∈ A, sampledNamers P A w S ≠ 0) ↔
          sampledNamers P A u S ∈ Finset.Icc 1 (Fintype.card V) := by
        have hN := sampledNamers_le (P := P) S A u
        generalize sampledNamers P A = c at hle hN ⊢
        rw [e, Finset.mem_Icc]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        omega
      simp only [bothNamed_eq, this])
  simp only [mul_one] at h
  simp only [Population.observedPairsPos, Population.observedPairsFrom, Nat.cast_sum]
  rw [h]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [bothNamed_eq]
  by_cases hall : ∀ u ∈ A, sampledNamers P A u S ≠ 0
  · have hAS : (A : Set V) ⊆ P.interviewed S 1 := fun u hu =>
      mem_interviewed_of_sampledNamers (hall u hu)
    rw [ite_eq_left hall, ite_eq_left hAS]
  · rw [ite_eq_right hall, ite_self]

/-- The indicators of a mutual relationship depend on the trace of the sample on the individuals who
name one of its members. -/
private lemma bothNamed_inter {A : Finset V} (S : Set V) :
    bothNamed P A (S ∩ (namers P A : Set V)) = bothNamed P A S := by
  refine Finset.prod_congr rfl fun u hu => ?_
  have h : (P.outsideNamers A u : Set V) ∩ (S ∩ (namers P A : Set V)) =
      (P.outsideNamers A u : Set V) ∩ S := by
    ext i
    simp only [Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, outsideNamers_subset_namers hu h.1⟩⟩
  rw [sampledNamers, h]

private lemma sampledNotBoth_inter {A : Finset V} (hA : A ∈ P.relationships 1 2) (S : Set V) :
    sampledNotBoth P A (S ∩ (namers P A : Set V)) = sampledNotBoth P A S := by
  have h : (A : Set V) ∩ (S ∩ (namers P A : Set V)) = (A : Set V) ∩ S := by
    ext i
    simp only [Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, subset_namers hA h.1⟩⟩
  rw [sampledNotBoth, bothNamed_inter, h, sampledNotBoth]

/-- The probability that a binomial variable is positive. -/
private lemma integral_one_sub_zero_pow (n : ℕ) :
    ∫ x, (1 - 0 ^ x : ℝ) ∂Bin(n, p) = 1 - (1 - (p : ℝ)) ^ n := by
  rw [integral_sub (integrable_const _) (integrable_binomial _), integral_pow_binomial]
  simp

/-- The probability that both members of a mutual relationship are named by individuals of the
sample outside it. -/
private lemma integral_bothNamed {A : Finset V} (hA : A ∈ P.relationships 1 2) :
    ∫ S, bothNamed P A S ∂setBer(Set.univ, p) = bothProb p P A := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (card_of_mem hA)
  have h := integral_pair (p := p) (P := P) huv (fun _ => 1) (fun x => 1 - 0 ^ x) fun x => 1 - 0 ^ x
  simp only [one_mul, integral_one_sub_zero_pow] at h
  simpa [bothNamed, bothProb, Finset.prod_pair huv] using h

/-- The probability that a member of a mutual relationship is in the sample and that one of its
members is not named by individuals of the sample outside it. -/
private lemma integral_sampledNotBoth {A : Finset V} (hA : A ∈ P.relationships 1 2) :
    ∫ S, sampledNotBoth P A S ∂setBer(Set.univ, p) =
      (1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (card_of_mem hA)
  have h1 := integral_pair (p := p) (P := P) huv (fun x => 1 - 0 ^ x) (fun _ => 1) fun _ => 1
  have h2 := integral_pair (p := p) (P := P) huv (fun x => 1 - 0 ^ x) (fun x => 1 - 0 ^ x)
    fun x => 1 - 0 ^ x
  simp only [mul_one, integral_one_sub_zero_pow] at h1 h2
  have h3 : ∀ S, sampledNotBoth P {u, v} S =
      (1 - 0 ^ (((({u, v} : Finset V) : Set V) ∩ S).ncard)) -
        (1 - 0 ^ (((({u, v} : Finset V) : Set V) ∩ S).ncard)) *
          (1 - 0 ^ sampledNamers P {u, v} u S) * (1 - 0 ^ sampledNamers P {u, v} v S) := by
    intro S
    rw [sampledNotBoth, bothNamed, Finset.prod_pair huv]; ring
  simp_rw [h3]
  rw [integral_sub (integrable_of_finite' _) (integrable_of_finite' _), h2, bothProb,
    Finset.prod_pair huv, h1]
  simp
  ring

/-- The variances and the covariance of the two indicators of a mutual relationship. -/
private lemma covariance_indicators {A : Finset V} (hA : A ∈ P.relationships 1 2) :
    cov[sampledNotBoth P A, sampledNotBoth P A; setBer(Set.univ, p)] =
      (1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A) *
        (1 - (1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A)) ∧
    cov[bothNamed P A, bothNamed P A; setBer(Set.univ, p)] =
      bothProb p P A * (1 - bothProb p P A) ∧
    cov[sampledNotBoth P A, bothNamed P A; setBer(Set.univ, p)] =
      -((1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A) * bothProb p P A) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [covariance_eq_integral_mul_sub]
  · have h : ∀ S, sampledNotBoth P A S * sampledNotBoth P A S = sampledNotBoth P A S := fun S => by
      rw [sampledNotBoth_eq]; split_ifs <;> simp
    simp_rw [h]
    rw [integral_sampledNotBoth hA]; ring
  · have h : ∀ S, bothNamed P A S * bothNamed P A S = bothNamed P A S := fun S => by
      rw [bothNamed_eq]; split_ifs <;> simp
    simp_rw [h]
    rw [integral_bothNamed hA]; ring
  · have h : ∀ S, sampledNotBoth P A S * bothNamed P A S = 0 := fun S => by
      rw [sampledNotBoth, bothNamed_eq]; split_ifs <;> simp
    simp_rw [h]
    rw [integral_bothNamed hA, integral_sampledNotBoth hA]; simp

/-- A sum over `0 ≤ i ≤ j` weighted by the numbers `M₁₁ᵢⱼ` is a sum over the mutual relationships.
-/
private lemma sum_range_popPairs (φ : ℕ → ℕ → ℝ) (G : Finset V → ℝ)
    (hG : ∀ A ∈ P.relationships 1 2, ∀ u v, u ≠ v → A = {u, v} →
      G A = φ #(P.outsideNamers A u) #(P.outsideNamers A v)) :
    ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
      (P.pairs i j : ℝ) * φ i j = ∑ A ∈ P.relationships 1 2, G A :=
  sum_sum_popPairs _ φ G fun A hA u v huv e _ => by
    rw [hG A hA u v huv e, ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le
      (card_outsideNamers_le A u)))]

/-- A sum over `1 ≤ i ≤ j` is the sum over `0 ≤ i ≤ j` when the terms with `i = 0` vanish. -/
private lemma sum_pos_eq_sum_range (N : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ j, f 0 j = 0) :
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc i N, f i j =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc i N, f i j := by
  rw [sum_range_eq_add, Finset.sum_eq_zero fun j _ => hf j, zero_add]

private lemma bothProb_pair {u v : V} (huv : u ≠ v) : bothProb p P {u, v} =
    (1 - (1 - (p : ℝ)) ^ #(P.outsideNamers {u, v} u)) *
      (1 - (1 - (p : ℝ)) ^ #(P.outsideNamers {u, v} v)) := by
  rw [bothProb, Finset.prod_pair huv]

private lemma integral_from_zero :
    ∫ S, (P.observedPairsFrom S 0 : ℝ) ∂setBer(Set.univ, p) =
      ∑ A ∈ P.relationships 1 2, (1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A) := by
  simp_rw [observedPairsFrom_zero_eq]
  rw [integral_finsetSum _ fun _ _ => integrable_of_finite' _]
  exact Finset.sum_congr rfl fun A hA => integral_sampledNotBoth hA

private lemma integral_pos :
    ∫ S, (P.observedPairsPos S : ℝ) ∂setBer(Set.univ, p) =
      ∑ A ∈ P.relationships 1 2, bothProb p P A := by
  simp_rw [observedPairsPos_eq]
  rw [integral_finsetSum _ fun _ _ => integrable_of_finite' _]
  exact Finset.sum_congr rfl fun A hA => integral_bothNamed hA

private lemma disjoint_namers_coe : ∀ A ∈ P.relationships 1 2, ∀ B ∈ P.relationships 1 2, A ≠ B →
    Disjoint (namers P A : Set V) (namers P B : Set V) := fun _ hA _ hB hAB =>
  Finset.disjoint_coe.2 (disjoint_namers hA hB hAB)

private lemma variance_from_zero :
    Var[fun S => (P.observedPairsFrom S 0 : ℝ); setBer(Set.univ, p)] =
      ∑ A ∈ P.relationships 1 2, (1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A) *
        (1 - (1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A)) := by
  rw [← covariance_self Measurable.of_discrete.aemeasurable]
  simp_rw [observedPairsFrom_zero_eq]
  rw [covariance_sum_of_trace (B := fun A => (namers P A : Set V)) disjoint_namers_coe
    (fun A hA => sampledNotBoth_inter hA) fun A hA => sampledNotBoth_inter hA]
  exact Finset.sum_congr rfl fun A hA => (covariance_indicators hA).1

private lemma variance_pos :
    Var[fun S => (P.observedPairsPos S : ℝ); setBer(Set.univ, p)] =
      ∑ A ∈ P.relationships 1 2, bothProb p P A * (1 - bothProb p P A) := by
  rw [← covariance_self Measurable.of_discrete.aemeasurable]
  simp_rw [observedPairsPos_eq]
  rw [covariance_sum_of_trace (B := fun A => (namers P A : Set V)) disjoint_namers_coe
    (fun A _ => bothNamed_inter) fun A _ => bothNamed_inter]
  exact Finset.sum_congr rfl fun A hA => (covariance_indicators hA).2.1

private lemma covariance_from_zero_pos :
    cov[fun S => (P.observedPairsFrom S 0 : ℝ), fun S => (P.observedPairsPos S : ℝ);
        setBer(Set.univ, p)] = ∑ A ∈ P.relationships 1 2,
      -((1 - (1 - (p : ℝ)) ^ 2) * (1 - bothProb p P A) * bothProb p P A) := by
  simp_rw [observedPairsFrom_zero_eq, observedPairsPos_eq]
  rw [covariance_sum_of_trace (B := fun A => (namers P A : Set V)) disjoint_namers_coe
    (fun A hA => sampledNotBoth_inter hA) fun A _ => bothNamed_inter]
  exact Finset.sum_congr rfl fun A hA => (covariance_indicators hA).2.2

private lemma one_sub_sq_pos (hp : (0 : ℝ) < p) : 0 < 1 - (1 - (p : ℝ)) ^ 2 := by
  have h1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  have h2 : 1 - (p : ℝ) < 1 := by linarith
  exact sub_pos.2 (pow_lt_one₀ h1 h2 two_ne_zero)

/-- The variance of `M̂₁₁`. -/
private lemma variance_Mhat_eq (hp : (0 : ℝ) < p) : Var[Mhat p P; setBer(Set.univ, p)] =
    P.numRelationships 1 2 * (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2) := by
  have h := P.variance_estimator (s := 1) (g := 2) (t := 1) (d := 1) p hp le_rfl (by norm_num)
    (.inl le_rfl)
  rw [tailProb_one, sub_sub_cancel] at h
  rw [← h]
  congr 1
  funext S
  rw [Mhat]; congr 1; ring

/-- If two populations give the same answers in the interviews of a one stage sample, a set of
individuals interviewed is a mutual relationship in both or in none. -/
private lemma mem_relationships_congr {Q Q' : Population V 1} {S : Set V}
    (hd : ∀ i ∈ Q.interviewed S 1, Q.names i = Q'.names i) {A : Finset V}
    (hA : (A : Set V) ⊆ Q.interviewed S 1) :
    A ∈ Q.relationships 1 2 ↔ A ∈ Q'.relationships 1 2 := by
  simp only [Population.mem_relationships]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · exact Population.isRelationship_congr fun j hj => hd j (hA hj)
  · exact Population.isRelationship_congr fun j hj => (hd j (hA hj)).symm

/-- The individuals of the sample who name `u` are known from the interviews. -/
private lemma sampledNamers_congr {Q Q' : Population V 1} {S : Set V}
    (hd : ∀ i ∈ Q.interviewed S 1, Q.names i = Q'.names i) (A : Finset V) (u : V) :
    sampledNamers Q A u S = sampledNamers Q' A u S := by
  have h : (Q.outsideNamers A u : Set V) ∩ S = (Q'.outsideNamers A u : Set V) ∩ S := by
    ext i
    refine and_congr_left fun hi => ?_
    rw [Finset.mem_coe, Finset.mem_coe, mem_outsideNamers, mem_outsideNamers,
      hd i (Q.interviewed_mono S (Nat.zero_le 1) hi)]
  rw [sampledNamers, h]

/-- The term of a mutual relationship `A` in the estimator of `M₁₁ᵢⱼ`; it is zero when no member of
`A` is in the sample. -/
private noncomputable def pairEstimator (p : I) (i j : ℕ) (P : Population V 1) (A : Finset V)
    (S : Set V) : ℝ :=
  (1 - 0 ^ ((A : Set V) ∩ S).ncard) * ((if i = j then 1 / 2 else 1) *
    (∑ u ∈ A, ∑ v ∈ A.erase u, indicatorEstimator p i (sampledNamers P A u S) *
      indicatorEstimator p j (sampledNamers P A v S)) / (1 - (1 - (p : ℝ)) ^ 2))

private lemma Mhatij_eq (i j : ℕ) (S : Set V) :
    Mhatij p i j P S = ∑ A ∈ P.relationships 1 2, pairEstimator p i j P A S := by
  rw [Mhatij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pairEstimator, one_sub_zero_pow]
  by_cases h : ((A : Set V) ∩ S).ncard = 0
  · simp [h]
  · rw [ite_eq_left (Nat.one_le_iff_ne_zero.2 h), ite_eq_right h, one_mul]

/-- The estimator of a mutual relationship has the expectation `1` if its members are named by `i`
and `j` individuals outside it, and `0` otherwise. -/
private lemma integral_pairEstimator (hp : (0 : ℝ) < p) {i j : ℕ} (hij : i ≤ j) {A : Finset V}
    (hA : A ∈ P.relationships 1 2) :
    ∫ S, pairEstimator p i j P A S ∂setBer(Set.univ, p) =
      if ∃ u v, u ≠ v ∧ A = {u, v} ∧ #(P.outsideNamers A u) = i ∧ #(P.outsideNamers A v) = j
        then 1 else 0 := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (card_of_mem hA)
  have hc := (one_sub_sq_pos hp).ne'
  have hT : ∀ n l, ∫ x, indicatorEstimator p l x ∂Bin(n, p) = if n = l then 1 else 0 :=
    integral_indicator_estimator hp
  have h1 := integral_pair (p := p) (P := P) huv (fun x => 1 - 0 ^ x) (indicatorEstimator p i)
    (indicatorEstimator p j)
  have h2 := integral_pair (p := p) (P := P) huv (fun x => 1 - 0 ^ x) (indicatorEstimator p j)
    (indicatorEstimator p i)
  rw [integral_one_sub_zero_pow, hT, hT] at h1 h2
  set κ : ℝ := if i = j then 1 / 2 else 1 with hκ
  have e1 : ({u, v} : Finset V).erase u = {v} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h' | h'⟩
      · exact absurd h' h
      · exact h'
    · rintro rfl; exact ⟨huv.symm, .inr rfl⟩
  have e2 : ({u, v} : Finset V).erase v = {u} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h' | h'⟩
      · exact h'
      · exact absurd h' h
    · rintro rfl; exact ⟨huv, .inl rfl⟩
  have h3 : ∀ S, pairEstimator p i j P {u, v} S =
      κ / (1 - (1 - (p : ℝ)) ^ 2) * ((1 - 0 ^ (((({u, v} : Finset V) : Set V) ∩ S).ncard)) *
          indicatorEstimator p i (sampledNamers P {u, v} u S) *
          indicatorEstimator p j (sampledNamers P {u, v} v S)) +
        κ / (1 - (1 - (p : ℝ)) ^ 2) * ((1 - 0 ^ (((({u, v} : Finset V) : Set V) ∩ S).ncard)) *
          indicatorEstimator p j (sampledNamers P {u, v} u S) *
          indicatorEstimator p i (sampledNamers P {u, v} v S)) := by
    intro S
    rw [pairEstimator, Finset.sum_pair huv, e1, e2, Finset.sum_singleton, Finset.sum_singleton]
    ring
  simp_rw [h3]
  rw [integral_add (integrable_of_finite' _) (integrable_of_finite' _), integral_const_mul,
    integral_const_mul, h1, h2]
  simp only [exists_pair_iff (c := fun w => #(P.outsideNamers {u, v} w)) huv]
  generalize #(P.outsideNamers {u, v} u) = a
  generalize #(P.outsideNamers {u, v} v) = b
  rcases hij.eq_or_lt with rfl | hij
  · have hκ' : κ = 1 / 2 := by simp [hκ]
    rw [hκ']
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
    field_simp
    norm_num
  · have hκ' : κ = 1 := by simp [hκ, hij.ne]
    rw [hκ']
    by_cases ha : a = i ∧ b = j
    · have h4 : ¬ a = j := by omega
      rw [ite_eq_left (Or.inl ha), ite_eq_left ha.1, ite_eq_left ha.2, ite_eq_right h4]
      field_simp; simp
    · by_cases hb : b = i ∧ a = j
      · have h4 : ¬ a = i := by omega
        rw [ite_eq_left (Or.inr hb), ite_eq_left hb.1, ite_eq_left hb.2, ite_eq_right h4]
        field_simp; simp
      · rw [ite_eq_right (not_or.2 ⟨ha, hb⟩)]
        have h5 : ∀ {q r : Prop} [Decidable q] [Decidable r] (_ : ¬ (q ∧ r)),
            (if q then (1 : ℝ) else 0) * (if r then 1 else 0) = 0 := by
          intro q r _ _ h
          by_cases hq : q
          · rw [ite_eq_right fun hr => h ⟨hq, hr⟩, mul_zero]
          · rw [ite_eq_right hq, zero_mul]
        rw [mul_assoc, mul_assoc, h5 ha, h5 fun h => hb h.symm]
        simp

/-- The individual whom `i` names in `twoStars`. -/
private def starCenter (m : ℕ) (i : Fin (2 * m + 2)) : Fin (2 * m + 2) :=
  if i.val = 1 ∨ (i.val ≠ 0 ∧ i.val % 2 = 0) then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- The population of `2 m + 2` individuals where `0` and `1` name each other and, of the others,
those with an even label name `0` and those with an odd label name `1`. -/
private def twoStars (m : ℕ) : Population (Fin (2 * m + 2)) 1 where
  names i := {starCenter m i}
  notMem_names i := by
    rw [Finset.mem_singleton, starCenter]
    intro h
    split_ifs at h with h1
    · have h2 : i.val = 0 := congrArg Fin.val h
      omega
    · exact h1 (.inl (congrArg Fin.val h))
  card_names _ := Finset.card_singleton _

/-- The two individuals who name each other in `twoStars`. -/
private def starPair (m : ℕ) : Finset (Fin (2 * m + 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}

private lemma relationships_twoStars (m : ℕ) : (twoStars m).relationships 1 2 = {starPair m} := by
  have hne : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨1, by omega⟩ := by simp
  have hs : ∀ i, (twoStars m).names i ⊆ starPair m := by
    intro i j hj
    rw [twoStars, Finset.mem_singleton] at hj
    rw [hj, starPair, starCenter]
    split_ifs <;> simp
  have hA0 : starPair m ∈ (twoStars m).relationships 1 2 := by
    refine Population.mem_relationships.2 ⟨Finset.card_pair hne, fun i hi => ?_⟩
    rw [Population.within_succ', Population.within_zero, Finset.singleton_biUnion]
    rw [starPair, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [twoStars, starCenter, starPair]
    · simp [twoStars, starCenter, starPair, Finset.pair_comm]
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hA0, fun A hA => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (card_of_mem hA ▸ two_pos)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 ((twoStars m).card_names i ▸ one_pos)
  exact Population.eq_of_mem_relationships hA hA0
    ((Population.mem_relationships.1 hA).2.names_subset le_rfl hi hx) (hs i hx)

/-- Each of the two individuals who name each other in `twoStars m` is named by `m` others. -/
private lemma le_card_outsideNamers_twoStars (m : ℕ) {u : Fin (2 * m + 2)} (hu : u ∈ starPair m) :
    m ≤ #((twoStars m).outsideNamers (starPair m) u) := by
  have key : ∀ r : ℕ, ∀ hr : r < 2, u.val = r →
      m ≤ #((twoStars m).outsideNamers (starPair m) u) := by
    intro r hr hur
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
      (t := (twoStars m).outsideNamers (starPair m) u)
      (fun t => (⟨2 * t.val + 2 + r, by omega⟩ : Fin (2 * m + 2))) (fun t _ => ?_)
      fun t _ t' _ h => Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)
    · simpa using h
    · rw [Finset.mem_coe, mem_outsideNamers, starPair, twoStars]
      simp only [starCenter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      refine ⟨by omega, ?_⟩
      split_ifs <;> simp only <;> omega
  rw [starPair, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact key 0 (by omega) rfl
  · exact key 1 (by omega) rfl

end Aux

/-- **Section 2** (`s2:wdot`). The number `w₁₁.` of mutual relationships observed, with none, one or both of
the individuals in the sample, is `w₁₁₀ + w₁₁₁ + w₁₁₂`, and it is `∑_{i ≥ 0} w₁₁.ᵢ. = w₁₁.₀. + w₁₁.₊.`. The
relationships counted in `w₁₁.₀.` have one individual or both in the sample. -/
theorem observed_pairs_sum (S : Set V) :
    P.observed 1 2 1 S 0 + P.observed 1 2 1 S 1 + P.observed 1 2 1 S 2 =
        ∑ i ∈ Finset.range (Fintype.card V + 1), P.observedPairsFrom S i ∧
      ∑ i ∈ Finset.range (Fintype.card V + 1), P.observedPairsFrom S i =
        P.observedPairsFrom S 0 + P.observedPairsPos S ∧
      ∀ A ∈ P.relationships 1 2, (A : Set V) ⊆ P.interviewed S 1 →
        (∃ u ∈ A, ((P.outsideNamers A u : Set V) ∩ S).ncard = 0) → 1 ≤ ((A : Set V) ∩ S).ncard := by
  classical
  refine ⟨?_, sum_range_eq_add _ _, ?_⟩
  · have h := sum_sum_observedPairs (P := P) S (Finset.range (Fintype.card V + 1)) (fun _ _ => 1)
      (fun _ => 1) fun A _ _ u v _ _ _ => by
        rw [ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le (sampledNamers_le S A u)))]
    simp only [mul_one, Finset.sum_boole] at h
    have h1 : ∑ i ∈ Finset.range (Fintype.card V + 1), P.observedPairsFrom S i =
        #((P.relationships 1 2).filter fun A : Finset V => (A : Set V) ⊆ P.interviewed S 1) := by
      simp only [Population.observedPairsFrom]
      exact_mod_cast h
    rw [h1]
    simp only [Population.observed, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have h2 := Population.ncard_inter_le hA S
    by_cases hAS : (A : Set V) ⊆ P.interviewed S 1
    · simp only [hAS, true_and]
      interval_cases ((A : Set V) ∩ S).ncard <;> simp
    · simp [hAS]
  · rintro A - hAS ⟨u, hu, h0⟩
    exact Nat.one_le_iff_ne_zero.2 (ncard_ne_zero_of_sampledNamers hAS hu h0)

/-- **Section 2** (`s2:Mdot`). `M₁₁ = ∑_{i ≥ 0} M₁₁ᵢ. = M₁₁₀. + M₁₁₊.`. -/
theorem pairs_sum :
    P.numRelationships 1 2 = ∑ i ∈ Finset.range (Fintype.card V + 1), P.pairsFrom i ∧
      P.numRelationships 1 2 = P.pairsFrom 0 + P.pairsPos := by
  have h1 : P.numRelationships 1 2 = ∑ i ∈ Finset.range (Fintype.card V + 1), P.pairsFrom i := by
    have h := sum_range_popPairs (P := P) (fun _ _ => 1) (fun _ => 1) fun _ _ _ _ _ _ => rfl
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    simp only [Population.pairsFrom, Population.numRelationships]
    exact_mod_cast h.symm
  exact ⟨h1, h1.trans (sum_range_eq_add _ _)⟩

/-- **Section 2** (`s2:bar-unbiased`). `M̄₁₁` is determined by the data of a one stage sample. -/
theorem determinedByData_Mbar : Population.DeterminedByData V 1 1 (Mbar (V := V) p) := by
  classical
  intro Q Q' S hd
  have h : ∀ i j, Q.observedPairs S i j = Q'.observedPairs S i j := by
    intro i j
    unfold Population.observedPairs
    congr 1
    ext A
    simp only [Finset.mem_filter, ← Population.interviewed_congr hd]
    have h1 := fun u => sampledNamers_congr hd A u
    simp only [sampledNamers] at h1
    simp only [h1]
    exact and_congr_left fun hA => mem_relationships_congr hd hA.1
  simp only [Mbar, Population.observedPairsPos, Population.observedPairsFrom, h]

/-- **Section 2** (`s2:bar`). The expected values of `w₁₁.₀.` and `w₁₁.₊.`, with `q = 1 - p`. -/
theorem integral_observedPairs :
    ∫ S, (P.observedPairsFrom S 0 : ℝ) ∂setBer(Set.univ, p) =
      (1 - (1 - (p : ℝ)) ^ 2) * ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (1 - p) ^ i) * (1 - (1 - p) ^ j)) ∧
    ∫ S, (P.observedPairsPos S : ℝ) ∂setBer(Set.univ, p) =
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * ((1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) := by
  constructor
  · rw [integral_from_zero, ← Finset.mul_sum]
    congr 1
    exact (sum_range_popPairs _ _ fun A _ u v huv e => by rw [e, bothProb_pair huv]).symm
  · rw [integral_pos, sum_pos_eq_sum_range _ _ fun j => by simp]
    exact (sum_range_popPairs _ _ fun A _ u v huv e => by rw [e, bothProb_pair huv]).symm

/-- **Section 2** (`s2:bar-unbiased`). `M̄₁₁ = w₁₁.₀. / (1 - q ^ 2) + w₁₁.₊.` is an unbiased estimator of
`M₁₁`. -/
theorem integral_Mbar (hp : (0 : ℝ) < p) :
    ∫ S, Mbar p P S ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ) := by
  have hc := (one_sub_sq_pos hp).ne'
  simp only [Mbar]
  rw [integral_add (integrable_of_finite' _) (integrable_of_finite' _), integral_div,
    (integral_observedPairs P).1, (integral_observedPairs P).2, mul_div_cancel_left₀ _ hc,
    sum_pos_eq_sum_range _ _ fun j => by simp, ← Finset.sum_add_distrib, (pairs_sum P).1,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Population.pairsFrom, Nat.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Section 2** (`s2:bar-moments`). The variances of `w₁₁.₀.` and `w₁₁.₊.` and their covariance. -/
theorem variance_observedPairs :
    Var[fun S => (P.observedPairsFrom S 0 : ℝ); setBer(Set.univ, p)] =
      (1 - (1 - (p : ℝ)) ^ 2) * ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
            (1 - (1 - (1 - (p : ℝ)) ^ 2) *
              ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j))) ∧
    Var[fun S => (P.observedPairsPos S : ℝ); setBer(Set.univ, p)] =
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
          ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) ∧
    cov[fun S => (P.observedPairsFrom S 0 : ℝ), fun S => (P.observedPairsPos S : ℝ);
        setBer(Set.univ, p)] =
      -∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ 2) *
          ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
          (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [variance_from_zero, ← sum_range_popPairs (fun i j =>
        (1 - (1 - (p : ℝ)) ^ 2) * (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
          (1 - (1 - (1 - (p : ℝ)) ^ 2) * (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j))))
        _ fun A _ u v huv e => by rw [e, bothProb_pair huv], Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  · rw [variance_pos, sum_pos_eq_sum_range _ _ fun j => by simp, ← sum_range_popPairs (fun i j =>
        (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
          (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)))
        _ fun A _ u v huv e => by rw [e, bothProb_pair huv]]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  · rw [covariance_from_zero_pos, sum_pos_eq_sum_range _ _ fun j => by simp, Finset.sum_neg_distrib,
      ← sum_range_popPairs (fun i j =>
        (1 - (1 - (p : ℝ)) ^ 2) * (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
          ((1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)))
        _ fun A _ u v huv e => by rw [e, bothProb_pair huv]]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring

/-- **Section 2** (`s2:bar-variance`). The variance of `M̄₁₁`, in the paper's four forms. -/
theorem variance_Mbar (hp : (0 : ℝ) < p) :
    Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
            (1 - (1 - (1 - (p : ℝ)) ^ 2) *
              ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j))) /
            (1 - (1 - (p : ℝ)) ^ 2) -
        ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
            ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) ∧
    Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
          (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2)) ∧
    Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
          (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2) ∧
    Var[Mbar p P; setBer(Set.univ, p)] =
      ((P.numRelationships 1 2 : ℝ) -
        ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
        (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2) := by
  have hc := (one_sub_sq_pos hp).ne'
  obtain ⟨hv0, hv1, hcov⟩ := variance_observedPairs (p := p) P
  have h1 : Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
            (1 - (1 - (1 - (p : ℝ)) ^ 2) *
              ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j))) /
            (1 - (1 - (p : ℝ)) ^ 2) -
        ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
            ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) := by
    have hcov' : cov[fun S => (P.observedPairsFrom S 0 : ℝ), fun S => (P.observedPairsPos S : ℝ);
        setBer(Set.univ, p)] = -((1 - (1 - (p : ℝ)) ^ 2) *
          ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
            (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
              ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j))) := by
      rw [hcov]
      simp only [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hadd : Var[Mbar p P; setBer(Set.univ, p)] =
        Var[fun S => (P.observedPairsFrom S 0 : ℝ) / (1 - (1 - (p : ℝ)) ^ 2); setBer(Set.univ, p)] +
          2 * cov[fun S => (P.observedPairsFrom S 0 : ℝ) / (1 - (1 - (p : ℝ)) ^ 2),
            fun S => (P.observedPairsPos S : ℝ); setBer(Set.univ, p)] +
          Var[fun S => (P.observedPairsPos S : ℝ); setBer(Set.univ, p)] :=
      variance_fun_add (memLp_two_of_finite _) (memLp_two_of_finite _)
    rw [hadd, covariance_fun_div_left, hcov', hv1]
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, hv0]
    simp_rw [← Finset.sum_mul]
    field_simp
    ring
  have h2 : Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
          (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2)) := by
    rw [h1, sum_pos_eq_sum_range _ _ fun j => by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    field_simp
    ring
  have h3 : Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
          (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2) := by
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  refine ⟨h1, h2, h3, ?_⟩
  have hM : (P.numRelationships 1 2 : ℝ) = ∑ i ∈ Finset.range (Fintype.card V + 1),
      ∑ j ∈ Finset.Icc i (Fintype.card V), (P.pairs i j : ℝ) := by
    rw [(pairs_sum P).1]; simp [Population.pairsFrom]
  rw [h3, hM, sum_pos_eq_sum_range _ _ fun j => by simp, ← Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Section 2** (`s2:bar-equal`). If `M₁₁ᵢⱼ = 0` for all `i ≥ 1`, then `M̄₁₁ = M̂₁₁`. -/
theorem Mbar_eq_Mhat (h : ∀ i j, 1 ≤ i → i ≤ j → P.pairs i j = 0) (S : Set V) :
    Mbar p P S = Mhat p P S := by
  classical
  have h0 : ∀ A ∈ P.relationships 1 2, bothNamed P A S = 0 := by
    intro A hA
    obtain ⟨u, v, huv, hle, e⟩ :=
      exists_ordered_pair (fun u => #(P.outsideNamers A u)) (card_of_mem hA)
    have hu : u ∈ A := by rw [e]; exact Finset.mem_insert_self u _
    have hu0 : #(P.outsideNamers A u) = 0 := by
      by_contra hne
      have h1 : 0 < P.pairs #(P.outsideNamers A u) #(P.outsideNamers A v) :=
        Finset.card_pos.2 ⟨A, Finset.mem_filter.2 ⟨hA, u, v, huv, e, rfl, rfl⟩⟩
      exact h1.ne' (h _ _ (Nat.one_le_iff_ne_zero.2 hne) hle)
    have hu1 : sampledNamers P A u S = 0 := by
      rw [sampledNamers, Finset.card_eq_zero.1 hu0]; simp
    exact Finset.prod_eq_zero hu (by simp [hu1])
  have h1 : 1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) := by ring
  rw [Mbar, observedPairsFrom_zero_eq, observedPairsPos_eq, Finset.sum_congr rfl h0,
    Finset.sum_const_zero, add_zero, h1, Mhat, Population.observedAtLeast_eq le_rfl (.inl le_rfl),
    Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [sampledNotBoth, h0 A hA, one_sub_zero_pow]
  by_cases h2 : ((A : Set V) ∩ S).ncard = 0
  · simp [h2]
  · simp [h2, Nat.one_le_iff_ne_zero]

/-- **Section 2** (`s2:bar-1111`). If `M₁₁ᵢⱼ = 0` for all `i ≥ 1` except `M₁₁₁₁`, the variance of `M̄₁₁` is
`(M₁₁ - M₁₁₁₁ p ^ 2) q ^ 2 / (1 - q ^ 2)`, and the ratio of the variances of `M̄₁₁` and `M̂₁₁` is
`1 - p ^ 2 (M₁₁₁₁ / M₁₁)`. The relative decrease in the variance is at most `p ^ 2`, which is attained only
when `M₁₁₁₁ = M₁₁`, that is, when `M₁₁₀. = 0`. -/
theorem variance_Mbar_of_pairs_one_one (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (h : ∀ i j, 1 ≤ i → i ≤ j → (i, j) ≠ (1, 1) → P.pairs i j = 0) (hM : 1 ≤ P.numRelationships 1 2) :
    Var[Mbar p P; setBer(Set.univ, p)] =
      ((P.numRelationships 1 2 : ℝ) - P.pairs 1 1 * p ^ 2) * (1 - p) ^ 2 / (1 - (1 - p) ^ 2) ∧
    Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] =
      1 - p ^ 2 * (P.pairs 1 1 / P.numRelationships 1 2) ∧
    1 - Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] ≤ p ^ 2 ∧
    (1 - Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] = p ^ 2 ↔
      P.pairs 1 1 = P.numRelationships 1 2) ∧
    (P.pairs 1 1 = P.numRelationships 1 2 ↔ P.pairsFrom 0 = 0) := by
  have hc := one_sub_sq_pos hp0
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have hM0 : (0 : ℝ) < P.numRelationships 1 2 := by exact_mod_cast hM
  have hN : 1 ≤ Fintype.card V := by
    obtain ⟨A, hA⟩ := Finset.card_pos.1 hM
    have h1 := card_of_mem hA
    have h2 := Finset.card_le_univ A
    omega
  have key : ∀ φ : ℕ → ℕ → ℝ, ∑ i ∈ Finset.Icc 1 (Fintype.card V),
      ∑ j ∈ Finset.Icc i (Fintype.card V), (P.pairs i j : ℝ) * φ i j = P.pairs 1 1 * φ 1 1 := by
    intro φ
    have h1 : 1 ∈ Finset.Icc 1 (Fintype.card V) := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
    rw [Finset.sum_eq_single_of_mem 1 h1 fun i hi hne => Finset.sum_eq_zero fun j hj => by
      rw [h i j (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hj).1 fun e => hne (Prod.ext_iff.1 e).1]
      simp]
    exact Finset.sum_eq_single_of_mem 1 h1 fun j hj hne => by
      rw [h 1 j le_rfl (Finset.mem_Icc.1 hj).1 fun e => hne (Prod.ext_iff.1 e).2]
      simp
  have hpos : P.pairsPos = P.pairs 1 1 := by
    have h1 := key fun _ _ => 1
    simp only [mul_one] at h1
    simp only [Population.pairsPos, Population.pairsFrom]
    exact_mod_cast h1
  have hsum : P.numRelationships 1 2 = P.pairsFrom 0 + P.pairs 1 1 := hpos ▸ (pairs_sum P).2
  have hvar : Var[Mbar p P; setBer(Set.univ, p)] =
      ((P.numRelationships 1 2 : ℝ) - P.pairs 1 1 * p ^ 2) * (1 - p) ^ 2 / (1 - (1 - p) ^ 2) := by
    rw [(variance_Mbar P hp0).2.2.2]
    simp_rw [mul_assoc (P.pairs _ _ : ℝ)]
    rw [key]
    congr 3
    ring
  have hratio : Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] =
      1 - p ^ 2 * (P.pairs 1 1 / P.numRelationships 1 2) := by
    rw [hvar, variance_Mhat_eq hp0]
    have := hq.ne'
    have := hc.ne'
    field_simp
  have hle : (P.pairs 1 1 : ℝ) / P.numRelationships 1 2 ≤ 1 := by
    rw [div_le_one hM0]
    exact_mod_cast hsum ▸ Nat.le_add_left _ _
  refine ⟨hvar, hratio, ?_, ?_, ?_⟩
  · rw [hratio, sub_sub_cancel]
    exact mul_le_of_le_one_right (sq_nonneg _) hle
  · rw [hratio, sub_sub_cancel, mul_eq_left₀ (pow_ne_zero 2 hp0.ne'), div_eq_one_iff_eq hM0.ne',
      Nat.cast_inj]
  · omega

/-- **Section 2** (`s2:bar-large`). For some values of the `M₁₁ᵢⱼ`, the relative decrease in the variance is
large: it can be arbitrarily close to one, whatever the sampling fraction. -/
theorem exists_large_decrease (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Q : Population (Fin N) 1), 1 ≤ Q.numRelationships 1 2 ∧
      1 - ε < 1 - Var[Mbar p Q; setBer(Set.univ, p)] / Var[Mhat p Q; setBer(Set.univ, p)] := by
  have hq0 : 0 < 1 - (p : ℝ) := by linarith
  have hq1 : 1 - (p : ℝ) < 1 := by linarith
  have hc := one_sub_sq_pos hp0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) hq1
  have hM : (twoStars m).numRelationships 1 2 = 1 := by
    rw [Population.numRelationships, relationships_twoStars, Finset.card_singleton]
  refine ⟨_, twoStars m, hM.ge, ?_⟩
  have hY : ∑ i ∈ Finset.Icc 1 (Fintype.card (Fin (2 * m + 2))),
      ∑ j ∈ Finset.Icc i (Fintype.card (Fin (2 * m + 2))), ((twoStars m).pairs i j : ℝ) *
        (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) =
          bothProb p (twoStars m) (starPair m) := by
    rw [sum_pos_eq_sum_range _ _ fun j => by simp]
    simp_rw [mul_assoc]
    rw [sum_range_popPairs (fun i j => (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j))
      (bothProb p (twoStars m)) fun A _ u v huv e => by rw [e, bothProb_pair huv],
      relationships_twoStars, Finset.sum_singleton]
  have hratio : Var[Mbar p (twoStars m); setBer(Set.univ, p)] /
      Var[Mhat p (twoStars m); setBer(Set.univ, p)] = 1 - bothProb p (twoStars m) (starPair m) := by
    rw [(variance_Mbar _ hp0).2.2.2, variance_Mhat_eq hp0, hY, hM]
    have := hq0.ne'
    have := hc.ne'
    field_simp
    simp
  rw [hratio, sub_sub_cancel]
  have h1 : ∀ u ∈ starPair m, 1 - (1 - (p : ℝ)) ^ m ≤
      1 - (1 - (p : ℝ)) ^ #((twoStars m).outsideNamers (starPair m) u) := fun u hu =>
    sub_le_sub_left (pow_le_pow_of_le_one hq0.le hq1.le (le_card_outsideNamers_twoStars m hu)) 1
  have h2 : 0 ≤ 1 - (1 - (p : ℝ)) ^ m := sub_nonneg.2 (pow_le_one₀ hq0.le hq1.le)
  have h3 : (1 - (1 - (p : ℝ)) ^ m) ^ 2 ≤ bothProb p (twoStars m) (starPair m) := by
    have h4 := Finset.prod_le_prod₀ (fun _ _ => h2) h1
    rwa [Finset.prod_const, card_of_mem (P := twoStars m)
      (by rw [relationships_twoStars]; exact Finset.mem_singleton_self _)] at h4
  nlinarith [sq_nonneg ((1 - (p : ℝ)) ^ m)]

/-- **Section 2** (`s2:bar-le`). The variance of `M̂₁₁` is greater than or equal to that of `M̄₁₁`, and it is
greater whenever `M₁₁ > M₁₁₀.`. -/
theorem variance_Mbar_le (hp : (0 : ℝ) < p) :
    Var[Mbar p P; setBer(Set.univ, p)] ≤ Var[Mhat p P; setBer(Set.univ, p)] ∧
      ((p : ℝ) < 1 → P.pairsFrom 0 < P.numRelationships 1 2 →
        Var[Mbar p P; setBer(Set.univ, p)] < Var[Mhat p P; setBer(Set.univ, p)]) := by
  have hc := one_sub_sq_pos hp
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  rw [(variance_Mbar P hp).2.2.2, variance_Mhat_eq hp]
  set Y := ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
    (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) with hY
  have h1 : ∀ i, 1 ≤ i → (p : ℝ) ≤ 1 - (1 - (p : ℝ)) ^ i := fun i hi => by
    have := pow_le_of_le_one hq (sub_le_self 1 hp.le) (Nat.one_le_iff_ne_zero.1 hi)
    linarith
  have h2 : (p : ℝ) ^ 2 * P.pairsPos ≤ Y := by
    simp only [Population.pairsPos, Population.pairsFrom, Nat.cast_sum, Finset.mul_sum, hY]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi1 := (Finset.mem_Icc.1 hi).1
    have h3 := mul_le_mul (h1 i hi1) (h1 j (hi1.trans (Finset.mem_Icc.1 hj).1)) hp.le
      (hp.le.trans (h1 i hi1))
    calc (p : ℝ) ^ 2 * P.pairs i j = P.pairs i j * ((p : ℝ) * p) := by ring
      _ ≤ P.pairs i j * ((1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = _ := by ring
  constructor
  · have hY0 : 0 ≤ Y := le_trans (by positivity) h2
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self _ hY0) (sq_nonneg _)) hc.le
  · intro hp1 hlt
    have h3 : 0 < P.pairsPos := by
      have := (pairs_sum P).2
      omega
    have hY0 : 0 < Y := lt_of_lt_of_le (mul_pos (pow_pos hp 2) (Nat.cast_pos.2 h3)) h2
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (sub_lt_self _ hY0) (pow_pos (sub_pos.2 hp1) 2)) hc

/-- **Section 2** (`s2:Mij`). An unbiased estimator for each `M₁₁ᵢⱼ`, `0 ≤ i ≤ j`, can be derived:
the estimator `Mhatij` is determined by the data of a one stage sample, does not use the population
size, and is unbiased. The paper states that there is one and does not go into the details. -/
theorem integral_Mhatij (hp : (0 : ℝ) < p) {i j : ℕ} (hij : i ≤ j) :
    Population.DeterminedByData V 1 1 (fun P S => Mhatij p i j P S) ∧
      ∫ S, Mhatij p i j P S ∂setBer(Set.univ, p) = (P.pairs i j : ℝ) := by
  refine ⟨fun Q Q' S hd => ?_, ?_⟩
  · have hF : (Q.relationships 1 2).filter (fun A : Finset V => 1 ≤ ((A : Set V) ∩ S).ncard) =
        (Q'.relationships 1 2).filter fun A : Finset V => 1 ≤ ((A : Set V) ∩ S).ncard := by
      have hd' : ∀ i ∈ Q'.interviewed S 1, Q'.names i = Q.names i := fun i hi =>
        (hd i (by rwa [Population.interviewed_congr hd])).symm
      ext A
      simp only [Finset.mem_filter]
      refine and_congr_left fun hA => ⟨fun h => ?_, fun h => ?_⟩
      · exact (mem_relationships_congr hd
          (subset_interviewed_of_ncard h (Nat.one_le_iff_ne_zero.1 hA))).1 h
      · exact (mem_relationships_congr hd'
          (subset_interviewed_of_ncard h (Nat.one_le_iff_ne_zero.1 hA))).1 h
    have hN := sampledNamers_congr hd
    simp only [sampledNamers] at hN
    simp only [Mhatij, hF, hN]
  · simp_rw [Mhatij_eq]
    rw [integral_finsetSum _ fun _ _ => integrable_of_finite' _,
      Finset.sum_congr rfl fun A hA => integral_pairEstimator hp hij hA, Population.pairs,
      Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp

end Goodman1961
