module

public import Goodman1961.General.Estimators

/-!
# Section 4: mutual relationships in a two stage one name sample

The paper's example of information that the estimators for `t < s` do not use: from a two stage one name
sample, mutual relationships are also observed when one of their individuals is in the second stage. If
each individual who enters a mutual relationship is named by exactly two individuals, then each
relationship has exactly two individuals outside it who name one of its members, and it is observed when
one of these four is in the sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

open Classical in
/-- The number of mutual relationships observed in a two stage one name sample such that one of their
individuals, or of the individuals who name one of them, is in the initial sample. -/
noncomputable def observedWithNamers (P : Population V 1) (S : Set V) : ℕ :=
  #((P.relationships 1 2).filter fun A : Finset V => (A : Set V) ⊆ P.interviewed S 2 ∧
    ∃ i ∈ S, i ∈ A ∨ ∃ j ∈ A, j ∈ P.names i)

section Aux

variable {P}

/-- The individuals who name a member of `A`. -/
private def namers (P : Population V 1) (A : Finset V) : Finset V :=
  Finset.univ.filter fun i => ∃ u ∈ A, u ∈ P.names i

private lemma mem_namers {A : Finset V} {i : V} : i ∈ namers P A ↔ ∃ u ∈ A, u ∈ P.names i := by
  simp [namers]

omit [Fintype V] [DecidableEq V] in
/-- In a one name sample, an individual names one individual. -/
private lemma eq_of_mem_names {i u v : V} (hu : u ∈ P.names i) (hv : v ∈ P.names i) : u = v :=
  Finset.card_le_one.1 (P.card_names i).le u hu v hv

/-- The members of a mutual relationship name a member of it. -/
private lemma subset_namers {A : Finset V} (hA : A ∈ P.relationships 1 2) : A ⊆ namers P A := by
  intro i hi
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (P.card_names i ▸ one_pos)
  exact mem_namers.2
    ⟨u, (Population.mem_relationships.1 hA).2.names_subset le_rfl hi hu, hu⟩

/-- The sets of those who name a member of one or another mutual relationship are disjoint. -/
private lemma disjoint_namers {A B : Finset V} (hA : A ∈ P.relationships 1 2)
    (hB : B ∈ P.relationships 1 2) (hAB : A ≠ B) : Disjoint (namers P A) (namers P B) := by
  refine Finset.disjoint_left.2 fun i hiA hiB => ?_
  obtain ⟨u, huA, hu⟩ := mem_namers.1 hiA
  obtain ⟨v, hvB, hv⟩ := mem_namers.1 hiB
  exact hAB (Population.eq_of_mem_relationships hA hB huA (eq_of_mem_names hv hu ▸ hvB))

/-- If the members of a mutual relationship are each named by two individuals, four individuals name
one of them. -/
private lemma card_namers {A : Finset V} (hA : A ∈ P.relationships 1 2)
    (h : ∀ i ∈ A, #(Finset.univ.filter fun j => i ∈ P.names j) = 2) : #(namers P A) = 4 := by
  have e : namers P A = A.biUnion fun u => Finset.univ.filter fun j => u ∈ P.names j := by
    ext i; simp [mem_namers]
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl h, Finset.sum_const,
    (Population.mem_relationships.1 hA).1]
  · rfl
  · exact fun u _ v _ huv => Finset.disjoint_left.2 fun i hu hv =>
      huv (eq_of_mem_names (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2)

/-- A mutual relationship is observed in two stages if someone who names one of its members is in
the sample. -/
private lemma subset_interviewed_two {A : Finset V} (hA : A ∈ P.relationships 1 2) {S : Set V}
    {i : V} (hiS : i ∈ S) (hi : i ∈ namers P A) : (A : Set V) ⊆ P.interviewed S 2 := by
  obtain ⟨u, huA, hu⟩ := mem_namers.1 hi
  have hu1 : u ∈ P.interviewed S 1 := by
    rw [P.interviewed_succ']; exact .inr ⟨i, hiS, hu⟩
  intro j hj
  rw [Finset.mem_coe, ← (Population.mem_relationships.1 hA).2 u huA, P.within_succ'] at hj
  rw [P.interviewed_succ']
  simp only [Population.within_zero, Finset.singleton_biUnion, Finset.mem_union,
    Finset.mem_singleton] at hj
  rcases hj with rfl | hj
  · exact .inl hu1
  · exact .inr ⟨u, hu1, hj⟩

/-- The relationships counted are those for which someone who names a member is in the sample. -/
private lemma observedWithNamers_eq (S : Set V) :
    observedWithNamers P S =
      #((P.relationships 1 2).filter fun A : Finset V => 1 ≤ ((namers P A : Set V) ∩ S).ncard) := by
  classical
  unfold observedWithNamers
  congr 1
  ext A
  simp only [Finset.mem_filter]
  refine and_congr_right fun hA => ?_
  rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero (Set.toFinite _), ← ne_eq,
    Set.ne_empty_iff_nonempty]
  constructor
  · rintro ⟨-, i, hiS, hi | hi⟩
    · exact ⟨i, subset_namers hA hi, hiS⟩
    · exact ⟨i, mem_namers.2 hi, hiS⟩
  · rintro ⟨i, hi, hiS⟩
    exact ⟨subset_interviewed_two hA hiS hi, i, hiS, .inr (mem_namers.1 hi)⟩

/-- The number of relationships counted is binomial, with parameters `M₁₁` and `1 - (1 - p) ^ 4`. -/
private lemma hasLaw_observedWithNamers
    (h : ∀ A ∈ P.relationships 1 2, ∀ i ∈ A, #(Finset.univ.filter fun j => i ∈ P.names j) = 2) :
    HasLaw (observedWithNamers P)
      Bin(P.numRelationships 1 2, ⟨tailProb 4 1 p, tailProb_mem 4 1 p⟩) setBer(Set.univ, p) := by
  classical
  have hB : Pairwise (Function.onFun Disjoint fun A : P.relationships 1 2 =>
      (namers P A.1 : Set V)) := fun A B hAB =>
    Finset.disjoint_coe.2 (disjoint_namers A.2 B.2 fun h => hAB (Subtype.ext h))
  have hE : iIndepFun (fun (A : P.relationships 1 2) (S : Set V) =>
      1 ≤ (S ∩ (namers P A.1 : Set V)).ncard) setBer(Set.univ, p) :=
    (iIndepFun_inter hB p).comp (fun _ T => 1 ≤ T.ncard) fun _ => .of_discrete
  have hlaw := hasLaw_ncard_of_iIndepFun hE (fun _ => .of_discrete)
    (r := ⟨tailProb 4 1 p, tailProb_mem 4 1 p⟩) fun A => by
      have h1 := (hasLaw_ncard_inter (namers P A.1) p).measureReal_eq (p := fun j => 1 ≤ j)
        .of_discrete
      rw [card_namers A.2 (h A.1 A.2)] at h1
      simp_rw [Set.inter_comm _ (namers P A.1 : Set V)]
      rw [h1, ← tailProb_eq_real]
  rw [Fintype.card_coe] at hlaw
  refine hlaw.congr (.of_forall fun S => ?_)
  rw [observedWithNamers_eq, ← Set.ncard_coe_finset]
  refine Eq.trans ?_ (Set.ncard_image_of_injective _ Subtype.val_injective)
  congr 1; ext A; simp [and_comm, Set.inter_comm]

end Aux

/-- **Section 4** (`s4:two-stage`). Suppose that each individual entering a mutual relationship is
named by exactly two individuals. From a two stage one name sample, the estimator `M̂₁₁`, which uses
the first stage only, is improved upon by the number of the mutual relationships observed with an
individual of the sample among their members and those who name them, divided by `1 - (1 - p) ^ 4`:
it is determined by the data, unbiased, and its variance `M₁₁ (1 - p) ^ 4 / (1 - (1 - p) ^ 4)` is
smaller if there is a mutual relationship. -/
theorem two_stage_improvement (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (h : ∀ A ∈ P.relationships 1 2, ∀ i ∈ A, #(Finset.univ.filter fun j => i ∈ P.names j) = 2) :
    Population.DeterminedByData V 1 2 (observedWithNamers (V := V)) ∧
    ∫ S, (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4) ∂setBer(Set.univ, p) =
      (P.numRelationships 1 2 : ℝ) ∧
    Var[fun S => (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - (p : ℝ)) ^ 4 / (1 - (1 - (p : ℝ)) ^ 4) ∧
    (1 ≤ P.numRelationships 1 2 →
      Var[fun S => (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4); setBer(Set.univ, p)] <
        Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ 2);
          setBer(Set.univ, p)]) := by
  classical
  have hq0 : 0 < 1 - (p : ℝ) := by linarith
  have hq1 : 1 - (p : ℝ) < 1 := by linarith
  have h4 : (1 - (p : ℝ)) ^ 4 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have h2 : (1 - (p : ℝ)) ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have h4' : 1 - (1 - (p : ℝ)) ^ 4 ≠ 0 := by linarith
  have hlaw := hasLaw_observedWithNamers (p := p) h
  have hvar : Var[fun S => (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4);
      setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - (p : ℝ)) ^ 4 / (1 - (1 - (p : ℝ)) ^ 4) := by
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, Population.variance_natCast p hlaw]
    simp only [tailProb_one]
    field_simp
    ring
  refine ⟨fun P P' S hd => ?_, ?_, hvar, fun hM => ?_⟩
  · unfold observedWithNamers
    congr 1
    ext A
    simp only [Finset.mem_filter, Population.mem_relationships, ← Population.interviewed_congr hd]
    have hS : ∀ i ∈ S, P.names i = P'.names i := fun i hi =>
      hd i (P.interviewed_mono S (Nat.zero_le 2) hi)
    have hN : (∃ i ∈ S, i ∈ A ∨ ∃ j ∈ A, j ∈ P.names i) ↔
        ∃ i ∈ S, i ∈ A ∨ ∃ j ∈ A, j ∈ P'.names i :=
      exists_congr fun i => and_congr_right fun hi => by rw [hS i hi]
    rw [hN]
    refine and_congr_left fun hA => and_congr_right fun _ => ⟨?_, ?_⟩
    · exact Population.isRelationship_congr fun j hj => hd j (hA.1 hj)
    · exact Population.isRelationship_congr fun j hj => (hd j (hA.1 hj)).symm
  · rw [integral_div, Population.integral_natCast p hlaw]
    simp only [tailProb_one]
    exact mul_div_cancel_right₀ _ h4'
  · have hv := P.variance_estimator (s := 1) (g := 2) (t := 1) (d := 1) p hp0 le_rfl (by norm_num)
      (.inl le_rfl)
    rw [tailProb_one] at hv
    rw [hvar, hv]
    have hM' : (0 : ℝ) < P.numRelationships 1 2 := by exact_mod_cast hM
    have e : (1 - (p : ℝ)) ^ 4 = ((1 - (p : ℝ)) ^ 2) ^ 2 := by ring
    rw [e] at h4 ⊢
    have hx : 0 < (1 - (p : ℝ)) ^ 2 := by positivity
    generalize (1 - (p : ℝ)) ^ 2 = x at *
    rw [sub_sub_cancel, div_lt_div_iff₀ (by linarith) (by linarith)]
    have : 0 < P.numRelationships 1 2 * x * (1 - x) := by
      have : 0 < 1 - x := by linarith
      positivity
    nlinarith

end Goodman1961
