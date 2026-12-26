module

public import Goodman1961.Estimation
public import Mathlib.Probability.Independence.Integration

/-!
# The simplified set of data of a population

The counts `w_j` of observed relationships and the number `z` of the other sampled individuals have
the law `simplifiedLaw g d p M T` (`hasLaw_simplified`), so the theory of `Goodman1961.Estimation`
applies to each population.

The laws with `M = 0` do not all come from populations. When no population has no relationship and
`T₀` other individuals, an estimator can be unbiased for every population and have a smaller
variance than `x / π` at the populations with one relationship and `T₀` other individuals
(`exists_variance_lt`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {g d : ℕ} {p : I}

/-- For each `T₀` there is an estimator that is unbiased for `M` for every `(M, T)` but `(0, T₀)`,
and that has at `(1, T₀)` a smaller variance than `x / π`: `x / π` plus a small multiple of
`(-(1 - π) / π) ^ x V(z)`, where `V(z)` has the expectation `1` for `T = T₀` and `0` for `T ≠ T₀`.
-/
theorem exists_variance_lt (hp : (0 : ℝ) < p) (hd : d ≤ g) (hlt : tailProb g d p < 1) (T₀ : ℕ) :
    ∃ f : (Finset.Icc d g → ℕ) × ℕ → ℝ,
      (∀ M T : ℕ, 1 ≤ M ∨ T ≠ T₀ → ∫ y, f y ∂simplifiedLaw g d p M T = M) ∧
        Var[f; simplifiedLaw g d p 1 T₀] <
          Var[fun y => (total y : ℝ) / tailProb g d p; simplifiedLaw g d p 1 T₀] := by
  set r : I := ⟨tailProb g d p, tailProb_mem g d p⟩ with hr
  have hr0 : (0 : ℝ) < r := tailProb_pos hp hd
  have hr1 : (r : ℝ) < 1 := hlt
  set ρ : ℝ := -(1 - r) / r with hρ
  have hρ0 : ρ < 0 := div_neg_of_neg_of_pos (by linarith) hr0
  set V : ℕ → ℝ := fun z => (z.choose T₀ : ℝ) * (-(1 - p) / p) ^ (z - T₀) / (p : ℝ) ^ T₀ with hV
  set U : (Finset.Icc d g → ℕ) × ℕ → ℝ := fun y => ρ ^ total y * V y.2 with hU
  have hprod (M T : ℕ) (φ ψ : ℕ → ℝ) : ∫ y, φ (total y) * ψ y.2 ∂simplifiedLaw g d p M T =
      (∫ x, φ x ∂Bin(M, r)) * ∫ z, ψ z ∂Bin(T, p) := by
    have hi : IndepFun (fun y => φ (total y)) (fun y => ψ y.2) (simplifiedLaw g d p M T) :=
      (indepFun_simplifiedLaw M T).comp (φ := fun w : Finset.Icc d g → ℕ => φ (∑ j, w j)) (ψ := ψ)
        (measurable_of_countable _) (measurable_of_countable _)
    have h1 := hi.integral_mul_eq_mul_integral (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable
    refine h1.trans (congrArg₂ _ ?_ ?_)
    · exact (hasLaw_total M T).integral_comp (measurable_of_countable φ).aestronglyMeasurable
    · exact (hasLaw_snd M T).integral_comp (measurable_of_countable ψ).aestronglyMeasurable
  have hVi (T : ℕ) : ∫ z, V z ∂Bin(T, p) = if T = T₀ then 1 else 0 :=
    integral_indicator_estimator hp T T₀
  have hUi (M T : ℕ) (h : 1 ≤ M ∨ T ≠ T₀) : ∫ y, U y ∂simplifiedLaw g d p M T = 0 := by
    rw [hU, hprod M T (fun x => ρ ^ x) V, integral_pow_binomial, hVi, hρ,
      mul_div_cancel₀ _ hr0.ne', neg_add_cancel]
    rcases h with h | h
    · rw [zero_pow (by omega), zero_mul]
    · rw [ite_eq_right h, mul_zero]
  have hmean (M T : ℕ) : ∫ y, (total y : ℝ) / r ∂simplifiedLaw g d p M T = M := by
    have h1 := hprod M T (fun x => (x : ℝ) / r) fun _ => 1
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
    rw [h1, integral_div]
    have h2 : HasLaw (fun x : ℕ => (x : ℝ)) Bin(ℝ, M, r) Bin(M, r) :=
      hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (P := Bin(M, r)) (by fun_prop)
    rw [integral_of_hasLaw_binomial h2, mul_div_cancel_left₀ _ hr0.ne']
  have hL (M T : ℕ) (f : (Finset.Icc d g → ℕ) × ℕ → ℝ) := memLp_simplifiedLaw (p := p) M T f
  set v := Var[U; simplifiedLaw g d p 1 T₀] with hv
  have hv0 : 0 ≤ v := variance_nonneg _ _
  set ε : ℝ := -ρ / (v + 1) with hε
  refine ⟨(fun y => (total y : ℝ) / r) + fun y => ε * U y, fun M T h => ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [integral_add ((hL M T _).integrable one_le_two) ((hL M T _).integrable one_le_two),
      hmean, integral_const_mul, hUi M T h, mul_zero, add_zero]
  · have hcov : cov[fun y => (total y : ℝ) / r, U; simplifiedLaw g d p 1 T₀] = ρ := by
      have e1 : (fun y : (Finset.Icc d g → ℕ) × ℕ => (total y : ℝ) / r) * U =
          fun y => ((total y : ℝ) * ρ ^ total y / r) * V y.2 := by ext y; simp [hU]; ring
      rw [covariance_eq_sub (hL _ _ _) (hL _ _ _), hUi 1 T₀ (.inl le_rfl), e1,
        hprod 1 T₀ (fun x => (x : ℝ) * ρ ^ x / r) V, integral_div,
        integral_mul_pow_binomial 0, hVi]
      simp only [ite_true, pow_zero, Nat.cast_zero, zero_add, one_mul, mul_one, mul_zero, sub_zero]
      field_simp
    rw [variance_add (hL _ _ _) (hL _ _ _), covariance_const_mul_right, hcov, variance_const_mul,
      ← hv]
    have h1 : 2 * (ε * ρ) + ε ^ 2 * v < 0 := by
      have h2 : 2 * (ε * ρ) + ε ^ 2 * v = -(ρ ^ 2 * (v + 2) / (v + 1) ^ 2) := by
        rw [hε]; field_simp; ring
      rw [h2, neg_lt_zero]
      have := sq_pos_of_neg hρ0
      positivity
    linarith

namespace Population

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (P : Population V k) (s g t d : ℕ) (p : I)

/-- The simplified set of data: the numbers `w_j`, `d ≤ j ≤ g`, of observed relationships with `j`
individuals in the sample, and the number `z` of sampled individuals who are in no relationship. -/
noncomputable def simplified (S : Set V) : (Finset.Icc d g → ℕ) × ℕ :=
  (fun j => P.observed s g t S j, P.sampledOutside s g S)

variable {P s g t d}

lemma total_simplified (S : Set V) :
    total (P.simplified s g t d S) = P.observedAtLeast s g t d S :=
  Finset.sum_coe_sort (Finset.Icc d g) fun j => P.observed s g t S j

/-- **Section 2** (`s2:trinomial`), for any `s` and `k`. The sampling scheme divides the `M`
relationships into a multinomial, by the numbers of their individuals in the sample: the counts of
observed relationships have the law `countLaw`. -/
theorem hasLaw_observed (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t) :
    HasLaw (fun S (j : Finset.Icc d g) => P.observed s g t S j)
      (countLaw g d p (P.numRelationships s g)) setBer(Set.univ, p) := by
  classical
  let e : Fin #(P.relationships s g) ≃ P.relationships s g := (P.relationships s g).equivFin.symm
  let N : Set V → Option (Finset.Icc d g) → ℕ := fun S =>
    countVec fun m => cell g d (((e m).1 : Set V) ∩ S).ncard
  have hind : iIndepFun (fun (m : Fin #(P.relationships s g)) (S : Set V) =>
      cell g d (((e m).1 : Set V) ∩ S).ncard) setBer(Set.univ, p) :=
    ((P.iIndepFun_ncard_inter s g p).comp (fun _ => cell g d) fun _ => .of_discrete).precomp
      e.injective
  have hlaw (m) : HasLaw (fun S : Set V => cell g d (((e m).1 : Set V) ∩ S).ncard) (cellLaw g d p)
      setBer(Set.univ, p) := by
    have h := hasLaw_ncard_inter (e m).1 p
    rw [(mem_relationships.1 (e m).2).1] at h
    exact (hasLaw_map (X := cell g d) (P := Bin(g, p)) Measurable.of_discrete.aemeasurable).comp h
  have hN : HasLaw N (multinomialMeasure #(P.relationships s g) (cellLaw g d p))
      setBer(Set.univ, p) :=
    (hasLaw_map (X := countVec)
      (P := Measure.pi fun _ : Fin #(P.relationships s g) => cellLaw g d p)
      (measurable_of_countable _).aemeasurable).comp (hind.hasLaw_pi hlaw)
  have h :=
    (hasLaw_map (X := fun (N : Option (Finset.Icc d g) → ℕ) (j : Finset.Icc d g) => N (some j))
    (P := multinomialMeasure #(P.relationships s g) (cellLaw g d p))
    measurable_comp_some.aemeasurable).comp hN
  refine h.congr (.of_forall fun S => funext fun j => ?_)
  have hj := Finset.mem_Icc.1 j.2
  change P.observed s g t S j = N S (some j)
  rw [observed_eq (hd.trans hj.1) (ht.imp_right fun h => by omega)]
  simp only [N, countVec, cell_eq_some]
  symm
  rw [← Finset.card_map e.toEmbedding, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1; ext A
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨(e m).2, hm⟩
  · rintro ⟨hA, hA'⟩
    exact ⟨⟨A, hA⟩, ⟨e.symm ⟨A, hA⟩, by simpa using hA', by simp⟩, rfl⟩

/-- The counts of observed relationships and the number `z` of sampled individuals who are in no
relationship are independent. -/
theorem indepFun_observed_sampledOutside (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t) :
    IndepFun (fun S (j : Finset.Icc d g) => P.observed s g t S j) (P.sampledOutside s g)
      setBer(Set.univ, p) := by
  classical
  have h := (P.indepFun_sampledOutside s g p).comp
    (φ := fun c (j : Finset.Icc d g) => #(Finset.univ.filter fun A => c A = (j : ℕ))) (ψ := id)
    (measurable_of_countable _) measurable_id
  rw [Function.id_comp] at h
  convert h using 1
  ext S j
  rw [observed_eq (hd.trans (Finset.mem_Icc.1 j.2).1)
    (ht.imp_right fun h => by have := (Finset.mem_Icc.1 j.2).1; omega)]
  simp only [Function.comp]
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1; ext A; simp [and_comm]

/-- **Section 2** (`s2:joint`), for any `s` and `k`. The joint law of the simplified set of data of
a population is the product of a multinomial and a binomial law. -/
theorem hasLaw_simplified (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t) :
    HasLaw (P.simplified s g t d)
      (simplifiedLaw g d p (P.numRelationships s g) (P.numOutside s g)) setBer(Set.univ, p) :=
  IndepFun.hasLaw_prod (P.hasLaw_observed p hd ht) (P.hasLaw_sampledOutside p)
    (P.indepFun_observed_sampledOutside p hd ht)

variable {p}

lemma integral_simplified (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t)
    (f : (Finset.Icc d g → ℕ) × ℕ → ℝ) :
    ∫ S, f (P.simplified s g t d S) ∂setBer(Set.univ, p) =
      ∫ y, f y ∂simplifiedLaw g d p (P.numRelationships s g) (P.numOutside s g) :=
  (P.hasLaw_simplified p hd ht).integral_comp (measurable_of_countable f).aestronglyMeasurable

lemma variance_simplified (hd : 1 ≤ d) (ht : s ≤ t ∨ g ≤ d + t)
    (f : (Finset.Icc d g → ℕ) × ℕ → ℝ) :
    Var[fun S => f (P.simplified s g t d S); setBer(Set.univ, p)] =
      Var[f; simplifiedLaw g d p (P.numRelationships s g) (P.numOutside s g)] := by
  rw [← (P.hasLaw_simplified p hd ht).map_eq,
    variance_map (measurable_of_countable f).aemeasurable Measurable.of_discrete.aemeasurable]
  rfl

end Population

end Goodman1961
