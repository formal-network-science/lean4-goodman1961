module

public import Goodman1961.General.Estimators

/-!
# Section 4: other kinds of `g` person relationships

A kind of `g` person relationship is a function `R` that gives, for each population, the sets of `g`
individuals that form such a relationship. The paper gives three conditions on `R` and on the data of
the snowball sample under which the number `N_g` of these relationships has an unbiased estimator, and
three ways to weaken them. In each case the estimator is determined by the data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s g : ℕ} {p : I}

/-- Condition (i): an individual can belong to at most one relationship. -/
def AtMostOne (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ P, ∀ A ∈ R P, ∀ B ∈ R P, ∀ i, i ∈ A → i ∈ B → A = B

/-- Condition (ii): the data of an `s` stage sample determine whether or not any given individual of the
initial sample belongs to a relationship. -/
def MembershipDetermined (s : ℕ) (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
    ∀ i ∈ S, (∃ A ∈ R P, i ∈ A) ↔ ∃ A ∈ R P', i ∈ A

/-- Condition (iii), and its form for `d` individuals: the data of an `s` stage sample determine whether
any set of `d` or more individuals of the initial sample belong to the very same relationship or
not. Condition (iii) is about two individuals; with (ii), it is the case `d = 1` for the relationships
that satisfy (i). -/
def TogetherDetermined (s d : ℕ) (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
    ∀ B : Finset V, (B : Set V) ⊆ S → d ≤ #B → ((∃ A ∈ R P, B ⊆ A) ↔ ∃ A ∈ R P', B ⊆ A)

/-- Condition (iii): the data of an `s` stage sample determine whether any two individuals of the
initial sample belong to the very same relationship or not. -/
def PairsDetermined (s : ℕ) (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((∃ A ∈ R P, i ∈ A ∧ j ∈ A) ↔ ∃ A ∈ R P', i ∈ A ∧ j ∈ A)

/-- The number of relationships with `d` or more individuals in the sample. -/
noncomputable def numAtLeast (R : Population V k → Finset (Finset V)) (d : ℕ) (P : Population V k)
    (S : Set V) : ℕ := by
  classical exact #((R P).filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard)

/-- The number of relationships to which an individual belongs. -/
def numContaining (R : Population V k → Finset (Finset V)) (P : Population V k) (i : V) : ℕ :=
  #((R P).filter fun A => i ∈ A)

section Aux

variable {R : Population V k → Finset (Finset V)} {P P' : Population V k} {S : Set V}

omit [Fintype V] [DecidableEq V] in
/-- Two families of sets, in each of which an individual belongs to at most one set, have the same
number of sets with `d ≥ 1` or more individuals in `S` if their traces of `d` or more elements on
`S` are the same. -/
private lemma card_filter_trace_eq [Finite V] {F F' : Finset (Finset V)} {d : ℕ} (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, ∀ B ∈ F, ∀ i, i ∈ A → i ∈ B → A = B)
    (hF' : ∀ A ∈ F', ∀ B ∈ F', ∀ i, i ∈ A → i ∈ B → A = B)
    (h : ∀ A ∈ F, d ≤ ((A : Set V) ∩ S).ncard → ∃ A' ∈ F', (A' : Set V) ∩ S = (A : Set V) ∩ S)
    (h' : ∀ A ∈ F', d ≤ ((A : Set V) ∩ S).ncard → ∃ A' ∈ F, (A' : Set V) ∩ S = (A : Set V) ∩ S) :
    #(F.filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard) =
      #(F'.filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard) := by
  classical
  have key : ∀ {G : Finset (Finset V)}, (∀ A ∈ G, ∀ B ∈ G, ∀ i, i ∈ A → i ∈ B → A = B) →
      #(G.filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard) =
        #((G.filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard).image
          fun A : Finset V => (A : Set V) ∩ S) := by
    intro G hG
    refine (Finset.card_image_of_injOn fun A hA B hB hAB => ?_).symm
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hA hB
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (s := (A : Set V) ∩ S) (by omega)
    have hi' : i ∈ (B : Set V) ∩ S := by
      have hAB' : (A : Set V) ∩ S = (B : Set V) ∩ S := hAB
      rwa [← hAB']
    exact hG A hA.1 B hB.1 i hi.1 hi'.1
  rw [key hF, key hF']
  congr 1
  ext T
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨A, ⟨hA, hdA⟩, rfl⟩
    obtain ⟨A', hA', e⟩ := h A hA hdA
    exact ⟨A', ⟨hA', by rwa [e]⟩, e⟩
  · rintro ⟨A, ⟨hA, hdA⟩, rfl⟩
    obtain ⟨A', hA', e⟩ := h' A hA hdA
    exact ⟨A', ⟨hA', by rwa [e]⟩, e⟩

omit [Fintype V] [DecidableEq V] in
/-- Two populations have the same number of relationships with `d ≥ 1` or more individuals in `S` if
each trace of `d` or more elements on `S` of a relationship of one is also that of a relationship of
the other. -/
private lemma numAtLeast_congr [Finite V] {d : ℕ} (hd : 1 ≤ d) (h1 : AtMostOne R)
    (h : ∀ A ∈ R P, d ≤ ((A : Set V) ∩ S).ncard → ∃ A' ∈ R P', (A' : Set V) ∩ S = (A : Set V) ∩ S)
    (h' : ∀ A ∈ R P', d ≤ ((A : Set V) ∩ S).ncard →
      ∃ A' ∈ R P, (A' : Set V) ∩ S = (A : Set V) ∩ S) :
    numAtLeast R d P S = numAtLeast R d P' S := by
  classical
  have := card_filter_trace_eq hd (h1 P) (h1 P') h h'
  unfold numAtLeast
  convert this

omit [DecidableEq V] in
/-- The number of relationships with `d` or more individuals in the sample is binomial, with
parameters `N_g` and the probability that `d` or more of `g` individuals are sampled, if an
individual belongs to at most one relationship. -/
private lemma hasLaw_numAtLeast (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R) (d : ℕ)
    (P : Population V k) :
    HasLaw (numAtLeast R d P) Bin(#(R P), ⟨tailProb g d p, tailProb_mem g d p⟩)
      setBer(Set.univ, p) := by
  classical
  have hB : Pairwise (Function.onFun Disjoint fun A : R P => (A.1 : Set V)) := fun A B hAB =>
    Set.disjoint_left.2 fun i hiA hiB => hAB (Subtype.ext (h1 P A.1 A.2 B.1 B.2 i hiA hiB))
  have hE : iIndepFun (fun (A : R P) (S : Set V) => d ≤ (S ∩ (A.1 : Set V)).ncard)
      setBer(Set.univ, p) :=
    (iIndepFun_inter hB p).comp (fun _ T => d ≤ T.ncard) fun _ => .of_discrete
  have h := hasLaw_ncard_of_iIndepFun hE (fun _ => .of_discrete)
    (r := ⟨tailProb g d p, tailProb_mem g d p⟩) fun A => by
      have h1 := (hasLaw_ncard_inter A.1 p).measureReal_eq (p := fun j => d ≤ j) .of_discrete
      rw [hR P A.1 A.2] at h1
      simp_rw [Set.inter_comm _ (A.1 : Set V)]
      rw [h1, ← tailProb_eq_real]
  rw [Fintype.card_coe] at h
  refine h.congr (.of_forall fun S => ?_)
  rw [numAtLeast, ← Set.ncard_coe_finset]
  refine Eq.trans ?_ (Set.ncard_image_of_injective _ Subtype.val_injective)
  congr 1; ext A; simp [and_comm, Set.inter_comm]

omit [DecidableEq V] in
/-- The expected value over the samples of a sum over the individuals of the sample. -/
private lemma integral_sum_mem (f : V → ℝ) :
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

/-- Each relationship of `g` individuals is counted `g` times in the sum over the individuals of the
numbers of relationships to which they belong. -/
private lemma sum_numContaining (hR : ∀ P, ∀ A ∈ R P, #A = g) (P : Population V k) :
    ∑ i, numContaining R P i = g * #(R P) := by
  simp only [numContaining, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl (hR P), Finset.sum_const, smul_eq_mul, mul_comm]

end Aux

/-- **Section 4** (`s4:other`). Under the conditions (i), (ii) and (iii), the number `N_g` of
relationships is estimated as in the preceding cases: the number of relationships with an individual or
more in the sample is determined by the data, and divided by `1 - (1 - p) ^ g` it is an unbiased estimator
of `N_g`, with variance `N_g (1 - p) ^ g / (1 - (1 - p) ^ g)`. -/
theorem other_relationships (hp : (0 : ℝ) < p) (hg : 1 ≤ g) {R : Population V k → Finset (Finset V)}
    (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R) (h2 : MembershipDetermined s R)
    (h3 : PairsDetermined s R) :
    Population.DeterminedByData V k s (numAtLeast R 1) ∧ ∀ P : Population V k,
      ∫ S, (numAtLeast R 1 P S : ℝ) / (1 - (1 - (p : ℝ)) ^ g) ∂setBer(Set.univ, p) = #(R P) ∧
      Var[fun S => (numAtLeast R 1 P S : ℝ) / (1 - (1 - (p : ℝ)) ^ g); setBer(Set.univ, p)] =
        #(R P) * (1 - (p : ℝ)) ^ g / (1 - (1 - (p : ℝ)) ^ g) := by
  have hr : tailProb g 1 p = 1 - (1 - (p : ℝ)) ^ g := tailProb_one g p
  have hr0 : (1 - (1 - (p : ℝ)) ^ g) ≠ 0 := hr ▸ (tailProb_pos hp hg).ne'
  refine ⟨fun P P' S hd => ?_, fun P => ⟨?_, ?_⟩⟩
  · have key : ∀ Q Q' : Population V k, (∀ i ∈ S, (∃ A ∈ R Q, i ∈ A) → ∃ A ∈ R Q', i ∈ A) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((∃ A ∈ R Q, i ∈ A ∧ j ∈ A) ↔ ∃ A ∈ R Q', i ∈ A ∧ j ∈ A)) →
        ∀ A ∈ R Q, 1 ≤ ((A : Set V) ∩ S).ncard →
          ∃ A' ∈ R Q', (A' : Set V) ∩ S = (A : Set V) ∩ S := by
      intro Q Q' hm ht A hA hAS
      obtain ⟨i, hiA, hiS⟩ := Set.nonempty_of_ncard_ne_zero (s := (A : Set V) ∩ S) (by omega)
      obtain ⟨A', hA', hiA'⟩ := hm i hiS ⟨A, hA, hiA⟩
      refine ⟨A', hA', Set.ext fun j => and_congr_left fun hjS => ?_⟩
      by_cases hij : i = j
      · subst hij; exact iff_of_true hiA' hiA
      constructor
      · intro hjA'
        obtain ⟨B, hB, hiB, hjB⟩ := (ht i hiS j hjS hij).2 ⟨A', hA', hiA', hjA'⟩
        rwa [h1 Q A hA B hB i hiA hiB]
      · intro hjA
        obtain ⟨B, hB, hiB, hjB⟩ := (ht i hiS j hjS hij).1 ⟨A, hA, hiA, hjA⟩
        rwa [h1 Q' A' hA' B hB i hiA' hiB]
    exact numAtLeast_congr le_rfl h1
      (key P P' (fun i hi => (h2 P P' S hd i hi).1) (h3 P P' S hd))
      (key P' P (fun i hi => (h2 P P' S hd i hi).2) fun i hi j hj hij =>
        (h3 P P' S hd i hi j hj hij).symm)
  · rw [integral_div, Population.integral_natCast p (hasLaw_numAtLeast hR h1 1 P)]
    simp only [hr]
    exact mul_div_cancel_right₀ _ hr0
  · simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, Population.variance_natCast p (hasLaw_numAtLeast hR h1 1 P)]
    simp only [hr]
    field_simp
    ring

/-- **Section 4** (`s4:other-overlap`). If (i) is not satisfied, but the data also determine the number of
relationships to which each individual of the initial sample belongs, an unbiased estimator of `N_g`
is the sum of these numbers divided by `p g`. -/
theorem other_relationships_overlapping (hp : (0 : ℝ) < p) (hg : 1 ≤ g)
    {R : Population V k → Finset (Finset V)} (hR : ∀ P, ∀ A ∈ R P, #A = g)
    (h : ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
      ∀ i ∈ S, numContaining R P i = numContaining R P' i) :
    Population.DeterminedByData V k s
        (fun P S => (∑ i ∈ S.toFinite.toFinset, (numContaining R P i : ℝ)) / (p * g)) ∧
      ∀ P : Population V k,
        ∫ S, (∑ i ∈ (S.toFinite.toFinset : Finset V), (numContaining R P i : ℝ)) / (p * g)
          ∂setBer(Set.univ, p) = #(R P) := by
  refine ⟨fun P P' S hd => ?_, fun P => ?_⟩
  · have hs : ∀ i ∈ S.toFinite.toFinset, (numContaining R P i : ℝ) = numContaining R P' i :=
      fun i hi => by rw [h P P' S hd i (S.toFinite.mem_toFinset.1 hi)]
    exact congrArg (· / ((p : ℝ) * g)) (Finset.sum_congr rfl hs)
  · have hg' : (g : ℝ) ≠ 0 := by positivity
    rw [integral_div, integral_sum_mem, ← Nat.cast_sum, sum_numContaining hR, Nat.cast_mul]
    field_simp

/-- **Section 4** (`s4:other-d`). If (ii) and (iii) are not satisfied, but the data determine whether any
set of `d` or more individuals of the initial sample belong to the very same relationship or not,
where `1 ≤ d ≤ g`, an unbiased estimator of `N_g` is the number of relationships with `d` or more
individuals in the sample, divided by the probability that `d` or more of `g` individuals are sampled. -/
theorem other_relationships_of_card (hp : (0 : ℝ) < p) {d : ℕ} (hd : 1 ≤ d) (hdg : d ≤ g)
    {R : Population V k → Finset (Finset V)} (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R)
    (h : TogetherDetermined s d R) :
    Population.DeterminedByData V k s (numAtLeast R d) ∧ ∀ P : Population V k,
      ∫ S, (numAtLeast R d P S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) = #(R P) := by
  refine ⟨fun P P' S hP => ?_, fun P => ?_⟩
  · have key : ∀ Q Q' : Population V k, (∀ B : Finset V, (B : Set V) ⊆ S → d ≤ #B →
        ((∃ A ∈ R Q, B ⊆ A) ↔ ∃ A ∈ R Q', B ⊆ A)) →
        ∀ A ∈ R Q, d ≤ ((A : Set V) ∩ S).ncard →
          ∃ A' ∈ R Q', (A' : Set V) ∩ S = (A : Set V) ∩ S := by
      intro Q Q' ht A hA hAS
      set T : Finset V := S.toFinite.toFinset with hT
      have hc : ∀ C : Finset V, ((C ∩ T : Finset V) : Set V) = (C : Set V) ∩ S := fun C => by
        simp [hT]
      have hn : ∀ C : Finset V, #(C ∩ T) = ((C : Set V) ∩ S).ncard :=
        fun C => by rw [← hc, Set.ncard_coe_finset]
      have hTS : ∀ C : Finset V, ((C ∩ T : Finset V) : Set V) ⊆ S := fun C => by
        rw [hc]; exact Set.inter_subset_right
      obtain ⟨A', hA', hBA'⟩ :=
        (ht (A ∩ T) (hTS A) (by rwa [hn])).1 ⟨A, hA, Finset.inter_subset_left⟩
      have hsub : (A : Set V) ∩ S ⊆ (A' : Set V) ∩ S := by
        rw [← hc]
        exact fun i hi => ⟨hBA' hi, hTS A hi⟩
      have hAS' : d ≤ ((A' : Set V) ∩ S).ncard :=
        hAS.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      obtain ⟨A'', hA'', hBA''⟩ :=
        (ht (A' ∩ T) (hTS A') (by rwa [hn])).2 ⟨A', hA', Finset.inter_subset_left⟩
      obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (s := (A : Set V) ∩ S) (by omega)
      have hiT : i ∈ ((A' ∩ T : Finset V) : Set V) := by rw [hc]; exact hsub hi
      have hAA : A = A'' := h1 Q A hA A'' hA'' i hi.1 (hBA'' hiT)
      refine ⟨A', hA', hsub.antisymm' ?_⟩
      rw [← hc, hAA]
      exact fun j hj => ⟨hBA'' hj, hTS A' hj⟩
    exact numAtLeast_congr hd h1 (key P P' (h P P' S hP))
      (key P' P fun B hB hdB => (h P P' S hP B hB hdB).symm)
  · rw [integral_div, Population.integral_natCast p (hasLaw_numAtLeast hR h1 d P)]
    exact mul_div_cancel_right₀ _ (tailProb_pos hp hdg).ne'

/-- **Section 4** (`s4:other-members`). If (iii) is not satisfied, but (i) and (ii) are, an unbiased
estimator of `N_g` is the number of individuals of the initial sample who belong to a relationship,
divided by `p g`. -/
theorem other_relationships_of_membership (hp : (0 : ℝ) < p) (hg : 1 ≤ g)
    {R : Population V k → Finset (Finset V)} (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R)
    (h2 : MembershipDetermined s R) :
    Population.DeterminedByData V k s (fun P S => {i ∈ S | ∃ A ∈ R P, i ∈ A}.ncard) ∧
      ∀ P : Population V k,
        ∫ S, ({i ∈ S | ∃ A ∈ R P, i ∈ A}.ncard : ℝ) / (p * g) ∂setBer(Set.univ, p) = #(R P) := by
  classical
  refine ⟨fun P P' S hd => ?_, fun P => ?_⟩
  · change Set.ncard _ = Set.ncard _
    congr 1
    ext i
    exact and_congr_right fun hi => h2 P P' S hd i hi
  · have hc : #(Finset.univ.filter fun i : V => ∃ A ∈ R P, i ∈ A) = g * #(R P) := by
      have h : (Finset.univ.filter fun i : V => ∃ A ∈ R P, i ∈ A) = (R P).biUnion id := by
        ext i; simp
      rw [h, Finset.card_biUnion (t := id) fun A hA B hB hAB =>
        Finset.disjoint_left.2 fun i hiA hiB => hAB (h1 P A hA B hB i hiA hiB)]
      simp only [id]
      rw [Finset.sum_congr rfl (hR P), Finset.sum_const, smul_eq_mul, mul_comm]
    have hlaw := hasLaw_ncard_inter (Finset.univ.filter fun i : V => ∃ A ∈ R P, i ∈ A) p
    rw [hc] at hlaw
    have hlaw' : HasLaw (fun S : Set V => {i ∈ S | ∃ A ∈ R P, i ∈ A}.ncard) Bin(g * #(R P), p)
        setBer(Set.univ, p) := by
      refine hlaw.congr (.of_forall fun S => ?_)
      change Set.ncard _ = Set.ncard _
      congr 1; ext i; simp [and_comm]
    have hg' : (g : ℝ) ≠ 0 := by positivity
    rw [integral_div, Population.integral_natCast p hlaw', Nat.cast_mul]
    field_simp

end Goodman1961
