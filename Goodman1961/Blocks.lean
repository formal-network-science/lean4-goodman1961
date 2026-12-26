module

public import Goodman1961.Population
public import Goodman1961.Basic.Probability.BernoulliSet

/-!
# The laws of the counts of observed relationships

Distinct relationships have no individual in common, so for a binomial sample the numbers of their
individuals in the sample are independent, each of law `Bin(g, p)`, and independent of the number
`z` of sampled individuals who are in no relationship. Hence the number of relationships with at
least `d` individuals in the sample is binomial (`hasLaw_observedAtLeast`), and `z` is binomial
(`hasLaw_sampledOutside`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

/-- The probability that a variable of law `Bin(g, p)` is at least `d`. -/
noncomputable def tailProb (g d : ℕ) (p : I) : ℝ :=
  ∑ j ∈ Finset.Icc d g, (g.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (g - j)

section TailProb

variable {g d : ℕ} {p : I}

lemma tailProb_eq_real (g d : ℕ) (p : I) : tailProb g d p = Bin(g, p).real {j | d ≤ j} := by
  have h : Bin(g, p).real {j | d ≤ j} = Bin(g, p).real (Finset.Icc d g : Set ℕ) := by
    refine measureReal_congr ?_
    have := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(g, p)))
    filter_upwards [this] with j hj
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact (and_iff_left hj).symm
  rw [h, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun j _ => (binomial_real_singleton g j p).symm

lemma tailProb_mem (g d : ℕ) (p : I) : tailProb g d p ∈ I := by
  rw [tailProb_eq_real]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The probability that a variable of law `Bin(g, p)` is less than `d`, and `tailProb`, sum to one.
-/
lemma tailProb_eq_one_sub (hd : d ≤ g + 1) :
    tailProb g d p =
      1 - ∑ j ∈ Finset.range d, (g.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (g - j) := by
  have h1 : ∑ j ∈ Finset.range (g + 1), (g.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (g - j) = 1 := by
    calc _ = ((p : ℝ) + (1 - p)) ^ g := by
          rw [add_pow]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := by simp
  have h2 : Finset.range (g + 1) = Finset.range d ∪ Finset.Icc d g := by ext; simp; omega
  rw [h2, Finset.sum_union (Finset.disjoint_left.2 fun j => by simp; omega)] at h1
  rw [tailProb]; linarith

/-- The probability that at least one of `g` individuals is in the sample. -/
lemma tailProb_one (g : ℕ) (p : I) : tailProb g 1 p = 1 - (1 - (p : ℝ)) ^ g := by
  rw [tailProb_eq_one_sub (by omega)]; simp

lemma tailProb_two_two (p : I) : tailProb 2 2 p = (p : ℝ) ^ 2 := by simp [tailProb]

lemma tailProb_pos (hp : (0 : ℝ) < p) (hd : d ≤ g) : 0 < tailProb g d p := by
  have h : (g.choose g : ℝ) * (p : ℝ) ^ g * (1 - p) ^ (g - g) ≤ tailProb g d p :=
    Finset.single_le_sum (f := fun j => (g.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (g - j))
      (fun j _ => binomial_nonneg) (Finset.mem_Icc.2 ⟨hd, le_rfl⟩)
  refine lt_of_lt_of_le ?_ h
  simpa using pow_pos hp g

end TailProb

namespace Population

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (P : Population V k) (s g t d : ℕ) (p : I)

/-- The number of `g` person `s` step relationships observed in a `t` stage sample with at least `d`
individuals in the initial sample `S`: the paper's `x_{sk} = w_{s,k,1} + ⋯ + w_{s,k,s+k}` for
`d = 1`, and its `w_{sk} = w_{s,k,k+1} + ⋯ + w_{s,k,s+k}` for `d = k + 1`. -/
noncomputable def observedAtLeast (S : Set V) : ℕ := ∑ j ∈ Finset.Icc d g, P.observed s g t S j

variable {P s g t d}

/-- A relationship with `j ≥ 1` individuals in the sample is observed when `t` is at least its
number of steps or at most `t` of its individuals are outside the sample. -/
lemma observed_eq {j : ℕ} (hj : 1 ≤ j) (ht : s ≤ t ∨ g ≤ j + t) (S : Set V) :
    P.observed s g t S j =
      #((P.relationships s g).filter fun A : Finset V => ((A : Set V) ∩ S).ncard = j) := by
  classical
  unfold observed
  congr 1
  ext A
  simp only [Finset.mem_filter]
  refine and_congr_right fun hA => and_iff_right_of_imp ?_
  rintro rfl
  exact subset_interviewed hA hj ht

lemma ncard_inter_le {A : Finset V} (hA : A ∈ P.relationships s g) (S : Set V) :
    ((A : Set V) ∩ S).ncard ≤ g := by
  rw [← (mem_relationships.1 hA).1, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

lemma observedAtLeast_eq (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t) (S : Set V) :
    P.observedAtLeast s g t d S =
      #((P.relationships s g).filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard) := by
  classical
  rw [observedAtLeast, Finset.sum_congr rfl fun j hj => P.observed_eq (t := t)
    (hd.trans (Finset.mem_Icc.1 hj).1)
    (ht.imp_right fun h => h.trans (Nat.add_le_add_right (Finset.mem_Icc.1 hj).1 t)) S]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun A : Finset V => ((A : Set V) ∩ S).ncard)
    (t := Finset.Icc d g)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.filter_filter]
    congr 1; ext A
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    rw [h]; exact (Finset.mem_Icc.1 hj).1
  · intro A hA
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hA
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hA.2, ncard_inter_le hA.1 S⟩)

variable (P s g) in
/-- The numbers of individuals of the relationships in the sample, and the trace of the sample on
the other individuals, are independent. -/
lemma iIndepFun_trace : iIndepFun (fun (i : Option (P.relationships s g)) (S : Set V) =>
    S ∩ i.elim (⋃ A : P.relationships s g, (A.1 : Set V))ᶜ fun A => (A.1 : Set V))
      setBer(Set.univ, p) :=
  iIndepFun_inter_option (B := fun A : P.relationships s g => (A.1 : Set V)) (fun A B hAB => by
    have := P.relationships_pairwiseDisjoint s g A.2 B.2 (fun h => hAB (Subtype.ext h))
    exact Finset.disjoint_coe.2 this) p

variable (P s g) in
/-- The numbers of individuals of the different relationships in the sample are independent. -/
lemma iIndepFun_ncard_inter : iIndepFun (fun (A : P.relationships s g) (S : Set V) =>
    ((A.1 : Set V) ∩ S).ncard) setBer(Set.univ, p) := by
  have h := (P.iIndepFun_trace s g p).precomp (Option.some_injective _)
  have h2 := h.comp (fun _ => Set.ncard) fun _ => .of_discrete
  convert h2 using 3
  simp [Set.inter_comm]

variable (P s g) in
/-- The number of sampled individuals who are in no relationship is independent of the numbers of
individuals of the relationships in the sample. -/
lemma indepFun_sampledOutside : IndepFun (fun (S : Set V) (A : P.relationships s g) =>
    ((A.1 : Set V) ∩ S).ncard) (P.sampledOutside s g) setBer(Set.univ, p) := by
  classical
  have h := (P.iIndepFun_trace s g p).indepFun_finset (Finset.univ.map .some) {none}
    (by simp) fun _ => .of_discrete
  have h2 := h.comp (φ := fun f (A : P.relationships s g) => (f ⟨some A, by simp⟩ : Set V).ncard)
    (ψ := fun f => (f ⟨none, by simp⟩ : Set V).ncard) .of_discrete .of_discrete
  convert h2 using 1
  · ext S A; simp [Set.inter_comm]
  · ext S
    simp only [sampledOutside, Function.comp, Option.elim_none]
    congr 1; ext i; simp

/-- The number `x` of observed relationships with at least `d` individuals in the sample is
binomial, with parameters `M` and the probability that at least `d` given individuals out of `g` are
sampled. -/
theorem hasLaw_observedAtLeast (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t) :
    HasLaw (P.observedAtLeast s g t d)
      Bin(P.numRelationships s g, ⟨tailProb g d p, tailProb_mem g d p⟩) setBer(Set.univ, p) := by
  classical
  have hE : iIndepFun (fun (A : P.relationships s g) (S : Set V) => d ≤ ((A.1 : Set V) ∩ S).ncard)
      setBer(Set.univ, p) :=
    (P.iIndepFun_ncard_inter s g p).comp (fun _ j => d ≤ j) fun _ => .of_discrete
  have h := hasLaw_ncard_of_iIndepFun hE (fun _ => .of_discrete)
    (r := ⟨tailProb g d p, tailProb_mem g d p⟩) fun A => by
      have h1 := (hasLaw_ncard_inter A.1 p).measureReal_eq (p := fun j => d ≤ j) .of_discrete
      rw [(mem_relationships.1 A.2).1] at h1
      rw [h1, ← tailProb_eq_real]
  rw [Fintype.card_coe] at h
  refine h.congr (.of_forall fun S => ?_)
  rw [observedAtLeast_eq hd ht, ← Set.ncard_coe_finset]
  refine Eq.trans ?_ (Set.ncard_image_of_injective _ Subtype.val_injective)
  congr 1; ext A; simp [and_comm]

/-- The number `z` of sampled individuals who are in no relationship is binomial. -/
theorem hasLaw_sampledOutside :
    HasLaw (P.sampledOutside s g) Bin(P.numOutside s g, p) setBer(Set.univ, p) := by
  have h := hasLaw_ncard_inter (Finset.univ.filter fun i : V => ∀ A ∈ P.relationships s g, i ∉ A) p
  refine h.congr (.of_forall fun S => ?_)
  simp only [sampledOutside]
  congr 1; ext i; simp [and_comm]

section Moments

omit [Fintype V] [DecidableEq V]

variable {n : ℕ} {r : I} {X : Set V → ℕ}

/-- Expectation of a function of a binomial variable with values in `ℕ`. -/
lemma hasLaw_natCast (hX : HasLaw X Bin(n, r) setBer(Set.univ, p)) :
    HasLaw (fun S => (X S : ℝ)) Bin(ℝ, n, r) setBer(Set.univ, p) :=
  (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (P := Bin(n, r)) (by fun_prop)).comp hX

lemma integral_natCast (hX : HasLaw X Bin(n, r) setBer(Set.univ, p)) :
    ∫ S, (X S : ℝ) ∂setBer(Set.univ, p) = n * r := by
  rw [integral_of_hasLaw_binomial (hasLaw_natCast p hX), mul_comm]

lemma variance_natCast (hX : HasLaw X Bin(n, r) setBer(Set.univ, p)) :
    Var[fun S => (X S : ℝ); setBer(Set.univ, p)] = n * r * (1 - r) :=
  variance_of_hasLaw_binomial (hasLaw_natCast p hX)

end Moments

/-- The estimator based on the relationships with at least `d` individuals in the sample is
unbiased. -/
theorem integral_estimator (hp : (0 : ℝ) < p) (hd : 1 ≤ d) (hdg : d ≤ g) (ht : s ≤ t ∨ g ≤ d + t) :
    ∫ S, (P.observedAtLeast s g t d S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) =
      P.numRelationships s g := by
  rw [integral_div, integral_natCast p (P.hasLaw_observedAtLeast p hd ht)]
  exact mul_div_cancel_right₀ _ (tailProb_pos hp hdg).ne'

/-- The variance of the estimator based on the relationships with at least `d` individuals in the
sample. -/
theorem variance_estimator (hp : (0 : ℝ) < p) (hd : 1 ≤ d) (hdg : d ≤ g)
    (ht : s ≤ t ∨ g ≤ d + t) :
    Var[fun S => (P.observedAtLeast s g t d S : ℝ) / tailProb g d p; setBer(Set.univ, p)] =
      P.numRelationships s g * (1 - tailProb g d p) / tailProb g d p := by
  have h := (tailProb_pos hp hdg).ne'
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const, variance_natCast p (P.hasLaw_observedAtLeast p hd ht)]
  field_simp

end Population

end Goodman1961
