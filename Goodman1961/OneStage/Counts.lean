module

public import Goodman1961.Basic.Probability.Multinomial
public import Goodman1961.General.Estimators

/-!
# Section 2: unbiased linear estimators of the number of mutual relationships

One stage and one name, `s = k = 1`. The number `M₁₁` of mutual relationships is estimated from the
number `y` of individuals in the sample who enter mutual relationships, from the numbers `y₁` and `y₂` of
those whose partner is outside and inside the sample, and from the number `x₁₁ = y₂ / 2 + y₁` of mutual
relationships observed. Among the unbiased linear functions of `y₁` and `y₂`, the last has the smallest
variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

namespace Population

/-- The number `y` of individuals in the sample who enter mutual relationships. -/
noncomputable def y (S : Set V) : ℕ := {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A}.ncard

/-- The number `y₁` of individuals in the sample who enter mutual relationships with individuals who do
not appear in the sample. -/
noncomputable def y₁ (S : Set V) : ℕ :=
  {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A ∧ ∃ j ∈ A, j ∉ S}.ncard

/-- The number `y₂` of individuals in the sample who enter mutual relationships with other individuals
in the sample. -/
noncomputable def y₂ (S : Set V) : ℕ :=
  {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A ∧ (A : Set V) ⊆ S}.ncard

end Population

/-- **Section 1** (`s1:mutual`). The mutual relationships are the pairs of individuals who would name
each other. -/
theorem mem_relationships_one_two {A : Finset V} :
    A ∈ P.relationships 1 2 ↔ ∃ i j, i ≠ j ∧ A = {i, j} ∧ j ∈ P.names i ∧ i ∈ P.names j := by
  have h := relationships_one_eq_cliques P
  rw [show P.relationships 1 2 = P.relationships 1 (1 + 1) from rfl, h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, hA⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
    refine ⟨i, j, hij, rfl, ?_, ?_⟩
    · rw [hA i (by simp)]; simp [hij.symm]
    · rw [hA j (by simp)]; simp [hij]
  · rintro ⟨i, j, hij, rfl, hj, hi⟩
    refine ⟨Finset.card_pair hij, fun a ha => ?_⟩
    have hone (a b : V) (hab : a ≠ b) (hb : b ∈ P.names a) : P.names a = {b} := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (P.card_names a)
      rw [hc] at hb ⊢
      rw [Finset.mem_singleton.1 hb]
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [hone a j hij hj]; ext b; simp; grind
    · rw [Finset.mem_singleton.1 ha, hone j i hij.symm hi]; ext b; simp; grind

/-- **Section 2** (`s2:members`). The number of individuals who enter mutual relationships is `2 M₁₁`, so
`2 M₁₁ + T₁₁ = N`. -/
theorem card_members :
    #(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships 1 2, i ∈ A) = 2 * P.numRelationships 1 2 ∧
      2 * P.numRelationships 1 2 + P.numOutside 1 2 = Fintype.card V := by
  have h := P.mul_numRelationships_add_numOutside 1 2
  refine ⟨?_, h⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun i : V => ∃ A ∈ P.relationships 1 2, i ∈ A
  have h3 : #(Finset.univ.filter fun i : V => ¬ ∃ A ∈ P.relationships 1 2, i ∈ A) =
      P.numOutside 1 2 := by
    rw [Population.numOutside]; congr 1; ext i; simp
  rw [h3, Finset.card_univ] at h2
  omega

/-- The relationships counted by the individuals of the sample: the number of sampled individuals who are
in a relationship with the property `q` is the sum over these relationships of their numbers of
individuals in the sample. -/
private lemma ncard_members_eq_sum (S : Set V) (q : Finset V → Prop) [DecidablePred q] :
    {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A ∧ q A}.ncard =
      ∑ A ∈ (P.relationships 1 2).filter q, ((A : Set V) ∩ S).ncard := by
  classical
  have h : {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A ∧ q A} =
      (((P.relationships 1 2).filter q).biUnion fun A => A.filter (· ∈ S) : Finset V) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_filter,
      Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hi, A, hA, hiA, hq⟩ => ⟨A, ⟨hA, hq⟩, hiA, hi⟩,
      fun ⟨A, ⟨hA, hq⟩, hiA, hi⟩ => ⟨hi, A, hA, hiA, hq⟩⟩
  rw [h, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  · intro A hA B hB hAB
    refine Finset.disjoint_left.2 fun i hiA hiB => hAB ?_
    exact Population.eq_of_mem_relationships (Finset.mem_filter.1 hA).1 (Finset.mem_filter.1 hB).1
      (Finset.mem_filter.1 hiA).1 (Finset.mem_filter.1 hiB).1

variable {P} in
private lemma subset_iff_ncard {A : Finset V} (hA : A ∈ P.relationships 1 2) (S : Set V) :
    (A : Set V) ⊆ S ↔ ((A : Set V) ∩ S).ncard = 2 := by
  have hc : (A : Set V).ncard = 2 := by
    rw [Set.ncard_coe_finset]; exact (Population.mem_relationships.1 hA).1
  constructor
  · intro h; rw [Set.inter_eq_left.2 h, hc]
  · intro h
    exact Set.inter_eq_left.1 (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega))

private lemma y_eq_sum (S : Set V) :
    P.y S = ∑ A ∈ P.relationships 1 2, ((A : Set V) ∩ S).ncard := by
  have h := ncard_members_eq_sum P S fun _ => True
  simp only [and_true, Finset.filter_true] at h
  exact h

private lemma y₂_eq (S : Set V) : P.y₂ S = 2 * P.observed 1 2 1 S 2 := by
  classical
  rw [Population.y₂, ncard_members_eq_sum P S fun A => (A : Set V) ⊆ S,
    P.observed_eq (by norm_num) (Or.inl le_rfl),
    Finset.sum_congr rfl fun A hA => (subset_iff_ncard (Finset.mem_filter.1 hA).1 S).1
      (Finset.mem_filter.1 hA).2, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  exact Finset.filter_congr fun A hA => subset_iff_ncard hA S

private lemma y₁_eq (S : Set V) : P.y₁ S = P.observed 1 2 1 S 1 := by
  classical
  have h (A : Finset V) : (∃ j ∈ A, j ∉ S) ↔ ¬ (A : Set V) ⊆ S := by
    simp [Set.not_subset]
  rw [Population.y₁, ncard_members_eq_sum P S fun A => ∃ j ∈ A, j ∉ S,
    P.observed_eq le_rfl (Or.inl le_rfl), Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h2 := Population.ncard_inter_le hA S
  simp only [h, subset_iff_ncard hA]
  split_ifs <;> omega

/-- **Section 2** (`s2:counts`). `y = y₁ + y₂`, and `y₂ / 2 = w₁₁₂` and `y₁ = w₁₁₁` are the numbers of
mutual relationships observed with both individuals and with only one individual in the sample. The
number of mutual relationships observed is `x₁₁ = y₂ / 2 + y₁`. -/
theorem counts (S : Set V) :
    P.y S = P.y₁ S + P.y₂ S ∧ P.y₂ S = 2 * P.observed 1 2 1 S 2 ∧ P.y₁ S = P.observed 1 2 1 S 1 ∧
      P.observedAtLeast 1 2 1 1 S = P.observed 1 2 1 S 2 + P.observed 1 2 1 S 1 := by
  have hx : P.observedAtLeast 1 2 1 1 S = P.observed 1 2 1 S 2 + P.observed 1 2 1 S 1 := by
    rw [Population.observedAtLeast, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by norm_num), add_comm]
  refine ⟨?_, y₂_eq P S, y₁_eq P S, hx⟩
  classical
  rw [y_eq_sum, y₂_eq, y₁_eq, P.observed_eq le_rfl (Or.inl le_rfl),
    P.observed_eq (by norm_num) (Or.inl le_rfl), Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h2 := Population.ncard_inter_le hA S
  split_ifs <;> omega

/-- **Section 2** (`s2:y`). The variable `y` has a binomial distribution with expected value `2 M₁₁ p`,
so `y / (2 p)` is an unbiased estimator of `M₁₁`. -/
theorem hasLaw_y :
    HasLaw P.y Bin(2 * P.numRelationships 1 2, p) setBer(Set.univ, p) ∧
      ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) = 2 * P.numRelationships 1 2 * p ∧
      (0 < (p : ℝ) →
        ∫ S, (P.y S : ℝ) / (2 * (p : ℝ)) ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ)) := by
  have hlaw : HasLaw P.y Bin(2 * P.numRelationships 1 2, p) setBer(Set.univ, p) := by
    have h := hasLaw_ncard_inter (Finset.univ.filter fun i : V => ∃ A ∈ P.relationships 1 2, i ∈ A) p
    rw [(card_members P).1] at h
    refine h.congr (.of_forall fun S => ?_)
    simp only [Population.y]
    congr 1; ext i; simp [and_comm]
  have hE := Population.integral_natCast p hlaw
  push_cast at hE
  refine ⟨hlaw, hE, fun hp => ?_⟩
  rw [integral_div, hE]
  field_simp

private lemma tailProb_two_two (p : I) : tailProb 2 2 p = (p : ℝ) ^ 2 := by simp [tailProb]

private lemma observedAtLeast_two (S : Set V) (t : ℕ) :
    P.observedAtLeast 1 2 t 2 S = P.observed 1 2 t S 2 := by simp [Population.observedAtLeast]

private lemma hasLaw_observed_two : ∃ r : I, (r : ℝ) = p ^ 2 ∧
    HasLaw (fun S => P.observed 1 2 1 S 2) Bin(P.numRelationships 1 2, r) setBer(Set.univ, p) :=
  ⟨⟨tailProb 2 2 p, tailProb_mem 2 2 p⟩, tailProb_two_two p,
    (P.hasLaw_observedAtLeast (s := 1) (g := 2) (t := 1) (d := 2) (p := p) (by norm_num)
      (Or.inl le_rfl)).congr (.of_forall fun S => (observedAtLeast_two P S 1).symm)⟩

/-- The number of relationships with exactly `j` individuals in the sample is binomial. -/
private lemma hasLaw_observed_one : ∃ r : I, (r : ℝ) = 2 * p * (1 - p) ∧
    HasLaw (fun S => P.observed 1 2 1 S 1) Bin(P.numRelationships 1 2, r) setBer(Set.univ, p) := by
  classical
  have hE : iIndepFun (fun (A : P.relationships 1 2) (S : Set V) => ((A.1 : Set V) ∩ S).ncard = 1)
      setBer(Set.univ, p) :=
    (P.iIndepFun_ncard_inter 1 2 p).comp (fun _ j => j = 1) fun _ => .of_discrete
  have hr : (2 * p * (1 - p) : ℝ) ∈ I := by
    constructor
    · have := p.2.1; have := p.2.2; nlinarith [mul_nonneg p.2.1 (sub_nonneg.2 p.2.2)]
    · nlinarith [sq_nonneg (2 * (p : ℝ) - 1)]
  have h := hasLaw_ncard_of_iIndepFun hE (fun _ => .of_discrete) (r := ⟨2 * p * (1 - p), hr⟩)
    fun A => by
      have h1 := (hasLaw_ncard_inter A.1 p).measureReal_eq (p := fun j => j = 1) .of_discrete
      rw [(Population.mem_relationships.1 A.2).1] at h1
      rw [h1, Set.ofPred_eq_eq_singleton, binomial_real_singleton]
      simp
  rw [Fintype.card_coe] at h
  refine ⟨⟨2 * p * (1 - p), hr⟩, rfl, h.congr (.of_forall fun S => ?_)⟩
  change P.observed 1 2 1 S 1 = _
  rw [P.observed_eq le_rfl (Or.inl le_rfl), ← Set.ncard_coe_finset]
  refine Eq.trans ?_ (Set.ncard_image_of_injective _ Subtype.val_injective)
  congr 1; ext A; simp [and_comm]

/-- **Section 2** (`s2:y2`). The variable `y₂ / 2` has a binomial distribution with expected value
`M₁₁ p ^ 2`, so `y₂ / (2 p ^ 2)` is an unbiased estimator of `M₁₁`. -/
theorem hasLaw_y₂ :
    (∃ r : I, (r : ℝ) = p ^ 2 ∧
      HasLaw (fun S => P.y₂ S / 2) Bin(P.numRelationships 1 2, r) setBer(Set.univ, p)) ∧
      ∫ S, (P.y₂ S : ℝ) / 2 ∂setBer(Set.univ, p) = P.numRelationships 1 2 * p ^ 2 ∧
      (0 < (p : ℝ) →
        ∫ S, (P.y₂ S : ℝ) / (2 * p ^ 2) ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ)) := by
  obtain ⟨r, hr, h⟩ := hasLaw_observed_two (p := p) P
  have h2 (S : Set V) : P.y₂ S / 2 = P.observed 1 2 1 S 2 := by rw [y₂_eq]; omega
  have hE := Population.integral_natCast p h
  rw [hr] at hE
  have hE' : ∫ S, (P.y₂ S : ℝ) / 2 ∂setBer(Set.univ, p) = P.numRelationships 1 2 * p ^ 2 := by
    rw [← hE]; congr 1; ext S; rw [y₂_eq]; push_cast; ring
  refine ⟨⟨r, hr, h.congr (.of_forall h2)⟩, hE', fun hp => ?_⟩
  have : ∀ S : Set V, (P.y₂ S : ℝ) / (2 * p ^ 2) = (P.y₂ S : ℝ) / 2 / p ^ 2 := fun S => by
    rw [div_div]
  simp_rw [this]
  rw [integral_div, hE']
  field_simp

/-- **Section 2** (`s2:y1`). The variable `y₁` has a binomial distribution with expected value
`M₁₁ 2 p q`, where `q = 1 - p`, so `y₁ / (2 p q)` is an unbiased estimator of `M₁₁`. -/
theorem hasLaw_y₁ :
    (∃ r : I, (r : ℝ) = 2 * p * (1 - p) ∧
      HasLaw P.y₁ Bin(P.numRelationships 1 2, r) setBer(Set.univ, p)) ∧
      ∫ S, (P.y₁ S : ℝ) ∂setBer(Set.univ, p) = P.numRelationships 1 2 * (2 * p * (1 - p)) ∧
      (0 < (p : ℝ) → (p : ℝ) < 1 →
        ∫ S, (P.y₁ S : ℝ) / (2 * p * (1 - p)) ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ)) := by
  obtain ⟨r, hr, h⟩ := hasLaw_observed_one (p := p) P
  have hlaw := h.congr (.of_forall (y₁_eq P))
  have hE := Population.integral_natCast p hlaw
  rw [hr] at hE
  refine ⟨⟨r, hr, hlaw⟩, hE, fun hp0 hp1 => ?_⟩
  rw [integral_div, hE]
  have : (1 - (p : ℝ)) ≠ 0 := by linarith
  field_simp

/-- **Section 2** (`s2:Ey`). `E y = E y₁ + E y₂ = M₁₁ (2 p q + 2 p ^ 2) = 2 M₁₁ p`. -/
theorem integral_y_eq :
    ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) =
        ∫ S, (P.y₁ S : ℝ) ∂setBer(Set.univ, p) + ∫ S, (P.y₂ S : ℝ) ∂setBer(Set.univ, p) ∧
      ∫ S, (P.y₁ S : ℝ) ∂setBer(Set.univ, p) + ∫ S, (P.y₂ S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships 1 2 * (2 * p * (1 - p) + 2 * p ^ 2) ∧
      P.numRelationships 1 2 * (2 * (p : ℝ) * (1 - p) + 2 * p ^ 2) = 2 * P.numRelationships 1 2 * p := by
  have h2 : ∫ S, (P.y₂ S : ℝ) ∂setBer(Set.univ, p) = 2 * (P.numRelationships 1 2 * p ^ 2) := by
    rw [← (hasLaw_y₂ P).2.1, integral_div]; ring
  refine ⟨?_, by rw [(hasLaw_y₁ P).2.1, h2]; ring, by ring⟩
  rw [← integral_add (integrable_of_finite' _) (integrable_of_finite' _)]
  refine integral_congr_ae (.of_forall fun S => ?_)
  beta_reduce
  rw [(counts P S).1]; push_cast; rfl

/-- **Section 2** (`s2:x`). The number `x₁₁` of mutual relationships observed has a binomial distribution
with expected value `M₁₁ (1 - q ^ 2)`, so `M̂₁₁ = x₁₁ / (1 - q ^ 2) = x₁₁ / (p (2 - p))` is an unbiased
estimator of `M₁₁`. -/
theorem hasLaw_x₁₁ :
    (∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ 2 ∧
      HasLaw (P.observedAtLeast 1 2 1 1) Bin(P.numRelationships 1 2, r) setBer(Set.univ, p)) ∧
      ∫ S, (P.observedAtLeast 1 2 1 1 S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships 1 2 * (1 - (1 - (p : ℝ)) ^ 2) ∧
      1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) ∧
      (0 < (p : ℝ) → ∫ S, (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)) ∂setBer(Set.univ, p) =
        (P.numRelationships 1 2 : ℝ)) := by
  obtain ⟨r, hr, hlaw, hE⟩ := hasLaw_x (p := p) P 1
  have h2 : 1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) := by ring
  refine ⟨⟨r, hr, hlaw⟩, hE, h2, fun hp => ?_⟩
  have h := integral_Mhat P hp le_rfl
  rw [show 1 - (1 - (p : ℝ)) ^ (1 + 1) = p * (2 - p) by ring] at h
  exact h

/-- **Section 2** (`s2:zero`). When the observed values of `y₁` and `y₂` are both zero, all four
estimators give zero; in particular if no individual appears in the sample, which has the probability
`q ^ N`. -/
theorem estimators_eq_zero :
    (∀ S : Set V, P.y₁ S = 0 → P.y₂ S = 0 →
      (P.y S : ℝ) / (2 * p) = 0 ∧ (P.y₂ S : ℝ) / (2 * p ^ 2) = 0 ∧
        (P.y₁ S : ℝ) / (2 * p * (1 - p)) = 0 ∧
        (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)) = 0) ∧
      P.y₁ ∅ = 0 ∧ P.y₂ ∅ = 0 ∧
      setBer((Set.univ : Set V), p).real {∅} = (1 - (p : ℝ)) ^ Fintype.card V := by
  refine ⟨fun S h1 h2 => ?_, by simp [Population.y₁], by simp [Population.y₂], ?_⟩
  · have h := counts P S
    have hy : P.y S = 0 := by omega
    have hx : P.observedAtLeast 1 2 1 1 S = 0 := by omega
    simp [h1, h2, hy, hx]
  · have h := (hasLaw_ncard_inter (Finset.univ : Finset V) p).measureReal_eq (p := fun j => j = 0)
      .of_discrete
    have h0 : {S : Set V | (((Finset.univ : Finset V) : Set V) ∩ S).ncard = 0} = {∅} := by
      ext S
      rw [Set.mem_ofPred_eq, Finset.coe_univ, Set.univ_inter, Set.ncard_eq_zero S.toFinite]
      rfl
    rw [h0] at h
    rw [h, Set.ofPred_eq_eq_singleton, binomial_real_singleton]
    simp

/-- **Section 2** (`s2:zero-limit`). The probability `q ^ N` of an empty sample is very small when `N` is
large. -/
theorem tendsto_empty_sample (hp : (0 : ℝ) < p) :
    Tendsto (fun N : ℕ => setBer((Set.univ : Set (Fin N)), p).real {∅}) atTop (𝓝 0) := by
  have h (N : ℕ) : setBer((Set.univ : Set (Fin N)), p).real {∅} = (1 - (p : ℝ)) ^ N := by
    have h := (hasLaw_ncard_inter (Finset.univ : Finset (Fin N)) p).measureReal_eq (p := fun j => j = 0)
      .of_discrete
    have h0 : {S : Set (Fin N) | (((Finset.univ : Finset (Fin N)) : Set (Fin N)) ∩ S).ncard = 0} =
        {∅} := by
      ext S
      rw [Set.mem_ofPred_eq, Finset.coe_univ, Set.univ_inter, Set.ncard_eq_zero S.toFinite]
      rfl
    rw [h0] at h
    rw [h, Set.ofPred_eq_eq_singleton, binomial_real_singleton]
    simp
  simp_rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [p.2.2]) (by linarith)

private lemma integral_linear (a b c : ℝ) :
    ∫ S, (a + b * P.y₁ S + c * P.y₂ S) ∂setBer(Set.univ, p) =
      a + b * (P.numRelationships 1 2 * (2 * p * (1 - p))) + c * (2 * (P.numRelationships 1 2 * p ^ 2)) := by
  have h2 : ∫ S, (P.y₂ S : ℝ) ∂setBer(Set.univ, p) = 2 * (P.numRelationships 1 2 * p ^ 2) := by
    rw [← (hasLaw_y₂ P).2.1, integral_div]; ring
  rw [integral_add (integrable_of_finite' _) (integrable_of_finite' _),
    integral_add (integrable_of_finite' _) (integrable_of_finite' _), integral_const_mul,
    integral_const_mul, (hasLaw_y₁ P).2.1, h2]
  simp

/-- **Section 2** (`s2:linear`). All linear functions of `y₁` and `y₂` that are unbiased estimators of
`M₁₁` are of the form `M̂(A) = A Y₁ + (1 - A) Y₂`, where `Y₁ = y₁ / (2 p q)` and `Y₂ = y₂ / (2 p ^ 2)`. -/
theorem unbiased_linear_iff (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (a b c : ℝ) :
    (∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, (a + b * Q.y₁ S + c * Q.y₂ S) ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ↔
    ∃ A : ℝ, ∀ u v : ℝ,
      a + b * u + c * v = A * (u / (2 * p * (1 - p))) + (1 - A) * (v / (2 * p ^ 2)) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  simp_rw [integral_linear]
  constructor
  · intro h
    obtain ⟨N₀, Q₀, hM₀, -⟩ := Population.exists_population (s := 1) (k := 1) le_rfl le_rfl 0 0
      (Or.inr (by simp [Population.Exceptional]))
    obtain ⟨N₁, Q₁, hM₁, -⟩ := Population.exists_population (s := 1) (k := 1) le_rfl le_rfl 1 0 (Or.inl le_rfl)
    have h0 := h N₀ Q₀
    have h1 := h N₁ Q₁
    rw [show Q₀.numRelationships 1 2 = 0 from hM₀] at h0
    rw [show Q₁.numRelationships 1 2 = 1 from hM₁] at h1
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_one, one_mul] at h0 h1
    subst h0
    refine ⟨b * (2 * p * (1 - p)), fun u v => ?_⟩
    have hc : 1 - b * (2 * p * (1 - p)) = c * (2 * p ^ 2) := by linarith
    rw [hc]
    field_simp
    ring
  · rintro ⟨A, hA⟩ N Q
    have ha := hA 0 0
    have hb := hA 1 0
    have hc := hA 0 1
    simp only [mul_zero, add_zero, zero_div, mul_one, zero_add] at ha hb hc
    subst ha
    simp only [zero_add] at hb hc
    rw [hb, hc]
    field_simp
    ring

/-- **Section 2** (`s2:trinomial`). The sampling scheme divides the `M₁₁` pairs into a trinomial with
probabilities `p ^ 2` (both individuals in the sample), `2 p q` (just one in) and `q ^ 2` (neither in):
`y₂ / 2` is the number in the first cell and `y₁` the number in the second. -/
theorem trinomial (a b : ℕ) (hab : a + b ≤ P.numRelationships 1 2) :
    setBer(Set.univ, p).real {S | P.y₂ S = 2 * a ∧ P.y₁ S = b} =
      ((P.numRelationships 1 2)! : ℝ) / (a ! * b ! * (P.numRelationships 1 2 - (a + b))!) *
        ((p : ℝ) ^ 2) ^ a * (2 * p * (1 - p)) ^ b *
        ((1 - (p : ℝ)) ^ 2) ^ (P.numRelationships 1 2 - (a + b)) := by
  classical
  have hset : {S : Set V | P.y₂ S = 2 * a ∧ P.y₁ S = b} =
      {S | (fun j : Finset.Icc 1 2 => P.observed 1 2 1 S j) =
        fun j : Finset.Icc 1 2 => if (j : ℕ) = 1 then b else a} := by
    ext S
    simp only [Set.mem_ofPred_eq, y₁_eq, y₂_eq, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ ⟨j, hj⟩
      rcases (by simpa [Finset.mem_Icc] using hj : 1 ≤ j ∧ j ≤ 2) with ⟨hj1, hj2⟩
      interval_cases j
      · simpa using h2
      · simpa using h1
    · intro h
      have h1 := h ⟨1, by simp⟩
      have h2 := h ⟨2, by simp⟩
      simp only [reduceIte] at h1 h2
      exact ⟨by simpa using h2, h1⟩
  have hsum (f : ℕ → ℕ) : ∑ j : Finset.Icc 1 2, f j = f 1 + f 2 := by
    rw [Finset.sum_coe_sort (Finset.Icc 1 2) f, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by norm_num)]
  have hprod (f : ℕ → ℝ) : ∏ j : Finset.Icc 1 2, f j = f 1 * f 2 := by
    rw [Finset.prod_coe_sort (Finset.Icc 1 2) f, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.prod_pair (by norm_num)]
  have hprod' (f : ℕ → ℕ) : ∏ j : Finset.Icc 1 2, f j = f 1 * f 2 := by
    rw [Finset.prod_coe_sort (Finset.Icc 1 2) f, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.prod_pair (by norm_num)]
  have hs := hsum fun j => if j = 1 then b else a
  have hf := hprod' fun j => (if j = 1 then b else a)!
  simp only [reduceIte, OfNat.ofNat_ne_one] at hs hf
  have hnone : (cellLaw 2 1 p).real {none} = (1 - (p : ℝ)) ^ 2 := by
    have h1 : ∑ o : Option (Finset.Icc 1 2), (cellLaw 2 1 p).real {o} = 1 := by
      rw [sum_measureReal_singleton]; simp
    rw [Fintype.sum_option] at h1
    simp only [cellLaw_real_some] at h1
    have h2 : ∑ j ∈ Finset.Icc 1 2, ((2 : ℕ).choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (2 - j) =
        2 * p * (1 - p) + p ^ 2 := by
      rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by norm_num)]; norm_num
    rw [Finset.sum_coe_sort (Finset.Icc 1 2) fun j =>
      ((2 : ℕ).choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (2 - j), h2] at h1
    linarith
  rw [hset, (P.hasLaw_observed p le_rfl (Or.inl le_rfl)).measureReal_eq
    (p := fun c => c = fun j : Finset.Icc 1 2 => if (j : ℕ) = 1 then b else a) .of_discrete,
    countLaw, map_measureReal_apply measurable_comp_some .of_discrete]
  change (multinomialMeasure _ _).real {c | (fun j => c (some j)) = _} = _
  rw [multinomialMeasure_real_counts _ _ _ (by rw [hs]; omega), hs, hf, hnone]
  simp only [cellLaw_real_some]
  rw [hprod fun j => (((2 : ℕ).choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (2 - j)) ^ if j = 1 then b else a]
  simp only [reduceIte, OfNat.ofNat_ne_one, add_comm b a]
  norm_num
  ring

omit [DecidableEq V] in
private lemma memLp (f : Set V → ℝ) : MemLp f 2 setBer((Set.univ : Set V), p) := memLp_two_of_finite f

/-- The second moments of `y₁ = w₁₁₁` and `y₂ / 2 = w₁₁₂` are those of the counts of a multinomial. -/
private lemma covariance_observed (a b : Finset.Icc 1 2) :
    cov[fun S => (P.observed 1 2 1 S a : ℝ), fun S => (P.observed 1 2 1 S b : ℝ);
        setBer(Set.univ, p)] =
      P.numRelationships 1 2 * ((if a = b then (cellLaw 2 1 p).real {some a} else 0) -
        (cellLaw 2 1 p).real {some a} * (cellLaw 2 1 p).real {some b}) := by
  have h := P.hasLaw_observed (s := 1) (g := 2) (t := 1) (d := 1) p le_rfl (Or.inl le_rfl)
  have h1 := covariance_map_fun (μ := setBer((Set.univ : Set V), p))
    (Z := fun S (j : Finset.Icc 1 2) => P.observed 1 2 1 S j) (X := fun w => (w a : ℝ))
    (Y := fun w => (w b : ℝ)) (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable h.aemeasurable
  rw [← h1, h.map_eq, countLaw, covariance_map_fun (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable measurable_comp_some.aemeasurable,
    covariance_multinomialMeasure]
  simp only [Option.some_inj]

private lemma cellLaw_two (p : I) : (cellLaw 2 1 p).real {some ⟨1, by simp⟩} = 2 * p * (1 - p) ∧
    (cellLaw 2 1 p).real {some ⟨2, by simp⟩} = (p : ℝ) ^ 2 := by
  constructor <;> rw [cellLaw_real_some] <;> norm_num

private lemma variance_y₁ : Var[fun S => (P.y₁ S : ℝ); setBer(Set.univ, p)] =
    P.numRelationships 1 2 * (2 * p * (1 - p)) * (1 - 2 * p * (1 - p)) := by
  have h := covariance_observed (p := p) P ⟨1, by simp⟩ ⟨1, by simp⟩
  rw [covariance_self Measurable.of_discrete.aemeasurable, (cellLaw_two p).1, ite_eq_left rfl] at h
  simp_rw [y₁_eq]
  rw [h]; ring

private lemma variance_half_y₂ : Var[fun S => (P.y₂ S : ℝ) / 2; setBer(Set.univ, p)] =
    P.numRelationships 1 2 * p ^ 2 * (1 - p ^ 2) := by
  have h := covariance_observed (p := p) P ⟨2, by simp⟩ ⟨2, by simp⟩
  rw [covariance_self Measurable.of_discrete.aemeasurable, (cellLaw_two p).2, ite_eq_left rfl] at h
  simp_rw [y₂_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  rw [h]; ring

private lemma covariance_y : cov[fun S => (P.y₁ S : ℝ), fun S => (P.y₂ S : ℝ) / 2; setBer(Set.univ, p)] =
    -(P.numRelationships 1 2 * (2 * p * (1 - p)) * p ^ 2) := by
  have h := covariance_observed (p := p) P ⟨1, by simp⟩ ⟨2, by simp⟩
  rw [(cellLaw_two p).1, (cellLaw_two p).2, ite_eq_right (by simp)] at h
  simp_rw [y₁_eq, y₂_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  rw [h]; ring

/-- **Section 2** (`s2:moments`). The variances of `Y₁ = y₁ / (2 p q)` and `Y₂ = y₂ / (2 p ^ 2)`, and their
covariance `-M₁₁`. -/
theorem variance_Y (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    Var[fun S => (P.y₁ S : ℝ) / (2 * p * (1 - p)); setBer(Set.univ, p)] =
        P.numRelationships 1 2 * (1 - 2 * p * (1 - p)) / (2 * p * (1 - p)) ∧
      Var[fun S => (P.y₂ S : ℝ) / (2 * p ^ 2); setBer(Set.univ, p)] =
        P.numRelationships 1 2 * (1 - p ^ 2) / p ^ 2 ∧
      cov[fun S => (P.y₁ S : ℝ) / (2 * p * (1 - p)), fun S => (P.y₂ S : ℝ) / (2 * p ^ 2);
        setBer(Set.univ, p)] = -P.numRelationships 1 2 := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have h2 : (fun S => (P.y₂ S : ℝ) / (2 * p ^ 2)) = fun S => (P.y₂ S : ℝ) / 2 * (1 / (p : ℝ) ^ 2) := by
    ext S; field_simp
  have h1 : (fun S => (P.y₁ S : ℝ) / (2 * p * (1 - p))) =
      fun S => (P.y₁ S : ℝ) * (1 / (2 * (p : ℝ) * (1 - p))) := by
    ext S; field_simp
  rw [h1, h2, variance_mul_const, variance_mul_const, covariance_mul_const_left,
    covariance_mul_const_right, variance_y₁, variance_half_y₂, covariance_y]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Section 2** (`s2:varA`). The variance of `M̂(A) = A Y₁ + (1 - A) Y₂`, in its two forms. -/
theorem variance_linear (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (A : ℝ) :
    Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (A ^ 2 * ((1 - 2 * p * (1 - p)) / (2 * p * (1 - p))) +
        (1 - A) ^ 2 * ((1 - p ^ 2) / p ^ 2) - 2 * A * (1 - A)) ∧
    P.numRelationships 1 2 * (A ^ 2 * ((1 - 2 * (p : ℝ) * (1 - p)) / (2 * p * (1 - p))) +
        (1 - A) ^ 2 * ((1 - p ^ 2) / p ^ 2) - 2 * A * (1 - A)) =
      P.numRelationships 1 2 * (A ^ 2 * (p + 2 * (1 - p)) - 4 * A * (1 - p) +
        (1 - p ^ 2) * (2 * (1 - p))) / (2 * p ^ 2 * (1 - p)) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  obtain ⟨h1, h2, h3⟩ := variance_Y P hp0 hp1
  refine ⟨?_, ?_⟩
  · rw [variance_fun_add (memLp _) (memLp _), variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right, h1, h2, h3]
    ring
  · field_simp
    ring

/-- **Section 2** (`s2:minA`). `A = 2 q / (p + 2 q)` minimizes the variance of `M̂(A)`, and it is the only
value that does if there is a mutual relationship. -/
theorem variance_linear_min (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (A : ℝ) :
    Var[fun S => 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] ≤
      Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] ∧
    (1 ≤ P.numRelationships 1 2 → A ≠ 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) →
      Var[fun S => 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] <
      Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)]) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have hd : (0 : ℝ) < p + 2 * (1 - p) := by linarith
  have key (B : ℝ) : Var[fun S => B * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
        (1 - B) * ((P.y₂ S : ℝ) / (2 * p ^ 2)); setBer(Set.univ, p)] =
      Var[fun S => 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] +
      P.numRelationships 1 2 * ((p + 2 * (1 - p)) * (B - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) ^ 2) /
        (2 * p ^ 2 * (1 - p)) := by
    rw [(variance_linear P hp0 hp1 _).1, (variance_linear P hp0 hp1 _).2,
      (variance_linear P hp0 hp1 _).1, (variance_linear P hp0 hp1 _).2]
    field_simp
    ring
  rw [key A]
  refine ⟨le_add_of_nonneg_right (by positivity), fun hM hA => lt_add_of_pos_right _ ?_⟩
  have h1 : (0 : ℝ) < P.numRelationships 1 2 := by exact_mod_cast hM
  have h2 : 0 < (A - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) ^ 2 := by
    have := sub_ne_zero.2 hA
    positivity
  positivity

/-- **Section 2** (`s2:Mhat`). The variance of `M̂₁₁` is `M₁₁ q ^ 2 / (p (2 - p))`. -/
theorem variance_x₁₁ (hp0 : (0 : ℝ) < p) :
    Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - p) ^ 2 / (p * (2 - p)) := by
  have h := variance_Mhat P hp0 le_rfl
  rw [show 1 - (1 - (p : ℝ)) ^ (1 + 1) = p * (2 - p) by ring] at h
  exact h

/-- **Section 2** (`s2:Mhat`). The unbiased linear estimator with the smallest variance is
`(Y₁ 2 q + Y₂ p) / (2 q + p) = (y₁ + y₂ / 2) / (p (2 - p)) = x₁₁ / (p (2 - p)) = M̂₁₁`, and its variance is
`M₁₁ q ^ 2 / (p (2 - p)) = M₁₁ q ^ 2 / (1 - q ^ 2)`. -/
theorem linear_min_eq_Mhat (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    (∀ S : Set V,
      2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2)) =
        (P.y₁ S + P.y₂ S / 2) / (p * (2 - p)) ∧
      ((P.y₁ S : ℝ) + P.y₂ S / 2) / (p * (2 - p)) =
        (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p))) ∧
    Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - p) ^ 2 / (p * (2 - p)) ∧
    P.numRelationships 1 2 * (1 - (p : ℝ)) ^ 2 / (p * (2 - p)) =
      P.numRelationships 1 2 * (1 - p) ^ 2 / (1 - (1 - p) ^ 2) ∧
    ∀ A : ℝ, Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)); setBer(Set.univ, p)] ≤
      Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have h2 : (0 : ℝ) < 2 - p := by linarith
  have hd : (p : ℝ) + 2 * (1 - p) = 2 - p := by ring
  have hx : 1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) := by ring
  have hlin (S : Set V) : 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
      (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2)) =
        (P.y₁ S + P.y₂ S / 2) / (p * (2 - p)) := by
    rw [hd]; field_simp; ring
  have hobs (S : Set V) : ((P.y₁ S : ℝ) + P.y₂ S / 2) / (p * (2 - p)) =
      (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)) := by
    have := counts P S
    rw [this.2.2.2, this.2.1, this.2.2.1]; push_cast; ring
  refine ⟨fun S => ⟨hlin S, hobs S⟩, variance_x₁₁ P hp0, by rw [hx], fun A => ?_⟩
  have h := (variance_linear_min P hp0 hp1 A).1
  simp_rw [hlin, hobs] at h
  exact h

/-- **Section 2** (`s2:A-q`). For `A = q`, the estimator is `Y₁ q + Y₂ p = (y₁ + y₂) / (2 p) = y / (2 p)`, and
its variance is `M₁₁ q / (2 p)`. -/
theorem linear_q (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    (∀ S : Set V,
      (1 - (p : ℝ)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + p * ((P.y₂ S : ℝ) / (2 * p ^ 2)) =
        (P.y₁ S + P.y₂ S) / (2 * p) ∧
      ((P.y₁ S : ℝ) + P.y₂ S) / (2 * p) = P.y S / (2 * p)) ∧
    Var[fun S => (P.y S : ℝ) / (2 * p); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - p) / (2 * p) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  refine ⟨fun S => ⟨?_, ?_⟩, ?_⟩
  · field_simp
  · rw [(counts P S).1]; push_cast; ring
  · have h := Population.variance_natCast p (hasLaw_y (p := p) P).1
    have h1 : (fun S => (P.y S : ℝ) / (2 * p)) = fun S => (P.y S : ℝ) * (1 / (2 * p)) := by
      ext S; field_simp
    rw [h1, variance_mul_const, h]
    push_cast
    field_simp

end Goodman1961
