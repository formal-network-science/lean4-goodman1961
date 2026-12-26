module

public import Goodman1961.Simplified

/-!
# Section 4: estimation of the number of `s + k` person `s` step `k` direction relationships

The estimator `x / (1 - (1 - p) ^ (s + k))` of `M` from an `s` stage `k` name snowball sample, and
the estimator based on the relationships with `d` or more individuals in the initial sample, which
serves for samples of fewer stages. Sections 2 and 3 are the cases `s = k = 1` and `k = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s g t : ℕ} {p : I} (P : Population V k)

/-- **Section 4** (`s4:cliques`). The `1 + k` person one step `k` direction relationships are the
cliques of `k + 1` persons: the sets of `k + 1` individuals each of whom would name the `k` others.
-/
theorem relationships_one_eq_cliques :
    P.relationships 1 (1 + k) =
      Finset.univ.filter fun A : Finset V => #A = k + 1 ∧ ∀ i ∈ A, P.names i = A.erase i := by
  ext A
  simp only [Population.mem_relationships, Finset.mem_filter, Finset.mem_univ, true_and,
    add_comm 1 k]
  refine and_congr_right fun hA => forall₂_congr fun i hi => ?_
  have h1 : P.within 1 i = insert i (P.names i) := by
    rw [Population.within_succ', Population.within_zero, Finset.singleton_biUnion,
      ← Finset.insert_eq]
  rw [h1]
  constructor
  · intro h
    rw [← h, Finset.erase_insert (P.notMem_names i)]
  · intro h
    rw [h, Finset.insert_erase hi]

/-- **Section 4** (`s4:detect-first`). When an individual of a relationship is in the sample, he and
the `k` individuals whom he names are in the sample or in the first stage. -/
theorem names_subset_interviewed_one {i : V} {S : Set V} (hi : i ∈ S) :
    insert i (P.names i) ⊆ (P.interviewed S 1).toFinite.toFinset ∧ #(insert i (P.names i)) =
      k + 1 := by
  refine ⟨fun j hj => ?_, by rw [Finset.card_insert_of_notMem (P.notMem_names i), P.card_names]⟩
  rw [Set.Finite.mem_toFinset, Population.mem_interviewed_iff]
  refine ⟨i, hi, ?_⟩
  rwa [Population.within_succ', Population.within_zero, Finset.singleton_biUnion,
    ← Finset.insert_eq]

/-- **Section 4** (`s4:detect`). If one individual or more of an `s + k` person `s` step `k`
direction relationship is in the sample, the relationship is detected in an `s` stage `k` name
snowball sample: `k` individuals are observed in the first stage, and the remaining `s - 1` in the
stages `2, …, s`. If `k + 1` individuals or more are in the sample, it is detected in an `s - 1`
stage sample. -/
theorem detected {A : Finset V} (hA : A ∈ P.relationships s (s + k)) (hs : 1 ≤ s) (S : Set V) :
    (1 ≤ ((A : Set V) ∩ S).ncard → (A : Set V) ⊆ P.interviewed S s) ∧
      (k + 1 ≤ ((A : Set V) ∩ S).ncard → (A : Set V) ⊆ P.interviewed S (s - 1)) := by
  obtain ⟨hg, hrel⟩ := Population.mem_relationships.1 hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hiA, hiS⟩ := Set.nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.1 h)
    obtain ⟨h1, h2⟩ := names_subset_interviewed_one P hiS
    have h3 : ((insert i (P.names i) : Finset V) : Set V) ⊆ (A : Set V) ∩ P.interviewed S 1 := by
      refine Set.subset_inter ?_ fun j hj => (Set.Finite.mem_toFinset _).1 (h1 hj)
      exact Finset.coe_subset.2 (Finset.insert_subset hiA (hrel.names_subset hs hiA))
    have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
    rw [Set.ncard_coe_finset, h2] at h4
    have h5 := Population.subset_interviewed_add hrel hs (S := S) (t := 1) (u := s - 1)
      ⟨i, h3 (Finset.mem_insert_self _ _)⟩ (by omega)
    rwa [Nat.add_sub_cancel' hs] at h5
  · have h5 := Population.subset_interviewed_add hrel hs (S := S) (t := 0) (u := s - 1)
    rw [zero_add, Population.interviewed_zero] at h5
    exact h5 (Set.nonempty_of_ncard_ne_zero (by omega)) (by omega)

/-- **Section 4** (`s4:observed`). The simplified set of data
`(w_{s,k,1}, …, w_{s,k,s+k}, z_{sk})` is determined by the data of an `s` stage sample, and
`(w_{s,k,k+1}, …, w_{s,k,s+k})` by those of an `s - 1` stage sample. -/
theorem determinedByData_simplified (s : ℕ) :
    Population.DeterminedByData V k s (fun P => P.simplified s (s + k) s 1) ∧
      Population.DeterminedByData V k (s - 1)
        (fun P S (j : Finset.Icc (k + 1) (s + k)) => P.observed s (s + k) (s - 1) S j) := by
  refine ⟨fun P P' S h => ?_, fun P P' S h => ?_⟩
  · refine Prod.ext (funext fun j => ?_) ?_
    · exact Population.observed_congr h j
    · exact Population.sampledOutside_congr le_rfl h
  · exact funext fun j => Population.observed_congr h j

/-- **Section 4** (`s4:x`). The number `x_{sk} = w_{s,k,1} + ⋯ + w_{s,k,s+k}` has a binomial
distribution with expected value `M_{sk} (1 - (1 - p) ^ (s + k))`. -/
theorem hasLaw_x (s : ℕ) :
    ∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ (s + k) ∧
      HasLaw (P.observedAtLeast s (s + k) s 1) Bin(P.numRelationships s (s + k), r)
        setBer(Set.univ, p) ∧
      ∫ S, (P.observedAtLeast s (s + k) s 1 S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships s (s + k) * (1 - (1 - (p : ℝ)) ^ (s + k)) := by
  refine ⟨⟨tailProb (s + k) 1 p, tailProb_mem _ _ _⟩, tailProb_one _ _, ?_, ?_⟩
  · exact P.hasLaw_observedAtLeast p le_rfl (.inl le_rfl)
  · rw [Population.integral_natCast p (P.hasLaw_observedAtLeast p le_rfl (.inl le_rfl)),
      ← tailProb_one]

/-- **Section 4** (`s4:unbiased`). The estimator `x_{sk} / (1 - (1 - p) ^ (s + k))` of `M_{sk}` is
unbiased, whether or not the population size is known. -/
theorem integral_Mhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + k) s 1 S : ℝ) /
      (1 - (1 - (p : ℝ)) ^ (s + k)) ∂setBer(Set.univ, p) =
      P.numRelationships s (s + k) := by
  obtain ⟨-, -, -, hE⟩ := hasLaw_x (p := p) P s
  have h0 : 0 < 1 - (1 - (p : ℝ)) ^ (s + k) := by
    rw [← tailProb_one]; exact tailProb_pos hp (by omega)
  rw [integral_div, hE, mul_div_cancel_right₀ _ h0.ne']

/-- **Section 4** (`s4:var`). The variance of `x_{sk} / (1 - (1 - p) ^ (s + k))`. -/
theorem variance_Mhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) := by
  obtain ⟨r, hr, hlaw, -⟩ := hasLaw_x (p := p) P s
  have h0 : 0 < 1 - (1 - (p : ℝ)) ^ (s + k) := by
    rw [← tailProb_one]; exact tailProb_pos hp (by omega)
  have h := Population.variance_natCast p hlaw
  simp_rw [div_eq_mul_inv _ (1 - (1 - (p : ℝ)) ^ (s + k))]
  rw [variance_mul_const, h, hr]
  field_simp
  ring

/-- **Section 4** (`s4:varhat`). The estimator `M̂ (1 - p) ^ (s + k) / (1 - (1 - p) ^ (s + k))` of
the variance of `M̂` is unbiased. -/
theorem integral_varhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
        (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) ∂setBer(Set.univ, p) =
      Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] := by
  rw [variance_Mhat P hp hs, integral_div, integral_mul_const, integral_Mhat P hp hs]

/-- **Section 4** (`s4:mvu-cartesian`). The argument of Theorem 1 for any `s` and `k`: if `f(w, z)`
is unbiased for `M` under the joint law of the simplified set of data for all the pairs `(M, T)` of
the Cartesian product of `{0, 1, 2, …}` with itself, its variance is no smaller than that of
`x / (1 - (1 - p) ^ (s + k))` for every `(M, T)`. -/
theorem variance_Mhat_le_of_cartesian (hp : (0 : ℝ) < p) (hs : 1 ≤ s)
    {f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ}
    (hf : ∀ M T : ℕ, ∫ y, f y ∂simplifiedLaw (s + k) 1 p M T = M) (M T : ℕ) :
    Var[fun y => (total y : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)); simplifiedLaw (s + k) 1 p M T] ≤
      Var[f; simplifiedLaw (s + k) 1 p M T] := by
  have h := variance_le_of_unbiased (g := s + k) (d := 1) hp (by omega) (T := T)
    (fun M _ => hf M T) (M := M) (.inl (by simpa using hf 0 T))
  rwa [tailProb_one] at h

/-- **Section 4** (`s4:mvu`), corrected. If the characteristics of the population, its size
included, are completely unknown, the estimator `M̂_{sk} = x_{sk} / (1 - (1 - p) ^ (s + k))` has
minimum variance among all unbiased estimators of `M_{sk}` based on the simplified set of data, at
every population except those with exactly one relationship and an exceptional number `T_{sk}` of
other individuals: `1 ≤ T ≤ k`, or `T = k + 1` when `s = 1`.

The paper makes no exception. It uses that `(M, T)` ranges through a Cartesian product, but no
population has `M = 0` and an exceptional `T`; the exceptions are necessary
(`exists_variance_lt_Mhat`). The population without individuals counts as a population here: if it
is excluded, `T = 0` is an exception too (`exists_variance_lt_Mhat_of_nonempty`). -/
theorem variance_Mhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k))
    (hP : ¬ (P.numRelationships s (s + k) = 1 ∧
      Population.Exceptional s k (P.numOutside s (s + k)))) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + k) s 1 S); setBer(Set.univ, p)] := by
  set T := P.numOutside s (s + k) with hT
  have hf' (M : ℕ) (h : 1 ≤ M ∨ ¬ Population.Exceptional s k T) :
      ∫ y, f y ∂simplifiedLaw (s + k) 1 p M T = M := by
    obtain ⟨N, Q, hQ, hQ'⟩ := Population.exists_population hs hk M T h
    have h1 := Q.integral_simplified (p := p) (s := s) (g := s + k) (t := s) le_rfl (.inl le_rfl) f
    rw [hf, hQ, hQ'] at h1
    exact h1.symm
  have h := variance_le_of_unbiased (g := s + k) (d := 1) hp (by omega) (T := T)
    (fun M hM => hf' M (.inl hM)) (M := P.numRelationships s (s + k)) (by
      by_cases hE : Population.Exceptional s k T
      · exact .inr fun h => hP ⟨h, hE⟩
      · exact .inl (by simpa using hf' 0 (.inr hE)))
  rw [tailProb_one] at h
  rw [P.variance_simplified le_rfl (.inl le_rfl)]
  refine le_trans (le_of_eq ?_) h
  rw [← P.variance_simplified (t := s) le_rfl (.inl le_rfl)]
  simp_rw [Population.total_simplified]

/-- **Section 4** (`s4:mvu-false`). The exceptions of `variance_Mhat_le` are necessary. For each
exceptional `T` there is an estimator that is unbiased for every population and has a smaller
variance than `M̂_{sk}` at every population with one relationship and `T` other individuals. -/
theorem exists_variance_lt_Mhat (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {T : ℕ} (hT : Population.Exceptional s k T) :
    ∃ f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) k),
        ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k)) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) k),
        Q.numRelationships s (s + k) = 1 → Q.numOutside s (s + k) = T →
        Var[fun S => f (Q.simplified s (s + k) s 1 S); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] := by
  have hlt : tailProb (s + k) 1 p < 1 := by
    rw [tailProb_one]
    have := pow_pos (sub_pos.2 hp1) (s + k)
    linarith
  obtain ⟨f, hf, hvar⟩ := exists_variance_lt (g := s + k) (d := 1) hp0 (by omega) hlt T
  refine ⟨f, fun N Q => ?_, fun N Q hM hQT => ?_⟩
  · rw [Q.integral_simplified le_rfl (.inl le_rfl)]
    refine hf _ _ ?_
    by_contra! h
    exact Population.not_exceptional hs Q (by omega) (h.2 ▸ hT)
  · rw [Q.variance_simplified le_rfl (.inl le_rfl), hM, hQT]
    refine lt_of_lt_of_eq hvar ?_
    have h := Q.variance_simplified (p := p) (s := s) (g := s + k) (t := s) (d := 1) le_rfl
      (.inl le_rfl) fun y => (total y : ℝ) / tailProb (s + k) 1 p
    rw [hM, hQT] at h
    rw [← h, tailProb_one]
    simp_rw [Population.total_simplified]

/-- **Section 4** (`s4:mvu-nonempty`). In `variance_Mhat_le` the population without individuals
counts as a population. If it is excluded, `T = 0` is also an exception: there is an estimator that
is unbiased for every nonempty population and has a smaller variance than `M̂_{sk}` at every
population that consists of the individuals of one relationship. -/
theorem exists_variance_lt_Mhat_of_nonempty (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) :
    ∃ f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) k), 1 ≤ N →
        ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k)) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) k),
        Q.numRelationships s (s + k) = 1 → Q.numOutside s (s + k) = 0 →
        Var[fun S => f (Q.simplified s (s + k) s 1 S); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] := by
  have hlt : tailProb (s + k) 1 p < 1 := by
    rw [tailProb_one]
    have := pow_pos (sub_pos.2 hp1) (s + k)
    linarith
  obtain ⟨f, hf, hvar⟩ := exists_variance_lt (g := s + k) (d := 1) hp0 (by omega) hlt 0
  refine ⟨f, fun N Q hN => ?_, fun N Q hM hQT => ?_⟩
  · rw [Q.integral_simplified le_rfl (.inl le_rfl)]
    refine hf _ _ ?_
    by_contra! h
    have h1 := Q.mul_numRelationships_add_numOutside s (s + k)
    rw [Fintype.card_fin, h.2, show Q.numRelationships s (s + k) = 0 by omega] at h1
    omega
  · rw [Q.variance_simplified le_rfl (.inl le_rfl), hM, hQT]
    refine lt_of_lt_of_eq hvar ?_
    have h := Q.variance_simplified (p := p) (s := s) (g := s + k) (t := s) (d := 1) le_rfl
      (.inl le_rfl) fun y => (total y : ℝ) / tailProb (s + k) 1 p
    rw [hM, hQT] at h
    rw [← h, tailProb_one]
    simp_rw [Population.total_simplified]

/-- **Section 4** (`s4:var-mvu`), corrected. The estimator
`M̂ (1 - p) ^ (s + k) / (1 - (1 - p) ^ (s + k))` of the variance of `M̂_{sk}` has minimum variance
among all unbiased estimators of this variance based on the simplified set of data, with the
exceptions of `variance_Mhat_le`. -/
theorem variance_varhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) =
        Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
          setBer(Set.univ, p)])
    (hP : ¬ (P.numRelationships s (s + k) = 1 ∧
      Population.Exceptional s k (P.numOutside s (s + k)))) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
        (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + k) s 1 S); setBer(Set.univ, p)] := by
  rcases p.2.2.lt_or_eq with hp1 | hp1
  swap
  · have h0 : (1 - (p : ℝ)) ^ (s + k) = 0 := by rw [hp1, sub_self, zero_pow (by omega)]
    simp only [h0, mul_zero, zero_div]
    refine le_trans (le_of_eq ?_) (variance_nonneg _ _)
    exact variance_zero _
  set c : ℝ := (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) with hc
  have hq := pow_pos (sub_pos.2 hp1) (s + k)
  have hq1 : 0 < 1 - (1 - (p : ℝ)) ^ (s + k) := by
    rw [← tailProb_one]; exact tailProb_pos hp (by omega)
  have hc0 : c ≠ 0 := (div_pos hq hq1).ne'
  have h := variance_Mhat_le P (f := fun y => c⁻¹ * f y) hp hs hk (fun N Q => by
    rw [integral_const_mul, hf, variance_Mhat Q hp hs, mul_div_assoc, ← hc, mul_comm (_ : ℝ) c,
      inv_mul_cancel_left₀ hc0]) hP
  rw [variance_const_mul] at h
  have h2 : (fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
      (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k))) =
      fun S => c * ((P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k))) := by
    ext S; rw [hc]; ring
  rw [h2, variance_const_mul]
  have hc2 : 0 < c ^ 2 := by positivity
  calc _ ≤ c ^ 2 * (c⁻¹ ^ 2 * _) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_mul]

/-- **Section 4** (`s4:var-mvu-false`). The exceptions of `variance_varhat_le` are necessary. For
each exceptional `T` there is an estimator of the variance of `M̂_{sk}` that is unbiased for every
population and has a smaller variance than the paper's at every population with one relationship and
`T` other individuals. It is a constant multiple of the estimator of `exists_variance_lt_Mhat`. -/
theorem exists_variance_lt_varhat (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {T : ℕ} (hT : Population.Exceptional s k T) :
    ∃ f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) k),
        ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) =
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)]) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) k),
        Q.numRelationships s (s + k) = 1 → Q.numOutside s (s + k) = T →
        Var[fun S => f (Q.simplified s (s + k) s 1 S); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
            (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] := by
  obtain ⟨f, hf, hvar⟩ := exists_variance_lt_Mhat hp0 hp1 hs hk hT
  set c : ℝ := (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) with hc
  have hq := pow_pos (sub_pos.2 hp1) (s + k)
  have hq1 : 0 < 1 - (1 - (p : ℝ)) ^ (s + k) := by
    rw [← tailProb_one]; exact tailProb_pos hp0 (by omega)
  have hc0 : 0 < c := div_pos hq hq1
  refine ⟨fun y => c * f y, fun N Q => ?_, fun N Q hM hQT => ?_⟩
  · rw [integral_const_mul, hf, variance_Mhat Q hp0 hs, mul_div_assoc, ← hc, mul_comm]
  · have h2 : (fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
        (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k))) =
        fun S => c * ((Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k))) := by
      ext S; rw [hc]; ring
    rw [h2, variance_const_mul, variance_const_mul]
    exact mul_lt_mul_of_pos_left (hvar N Q hM hQT) (by positivity)

/-- The estimator based on the numbers `w_j`, `d ≤ j ≤ g`, only: `x / π` has minimum variance among
the unbiased estimators based on them, at every population, where `π` is the probability that `d` or
more of `g = s + k` individuals are in the sample. Without `z`, the equation for `M = 0` holds for
every population. -/
theorem variance_estimator_le_of_counts (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k) {d : ℕ}
    (hd : 1 ≤ d) (hdg : d ≤ s + k) (ht : s ≤ t ∨ s + k ≤ d + t) {f : (Finset.Icc d (s + k) → ℕ) → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (fun j => Q.observed s (s + k) t S j) ∂setBer(Set.univ, p) =
        Q.numRelationships s (s + k)) :
    Var[fun S => (P.observedAtLeast s (s + k) t d S : ℝ) / tailProb (s + k) d p;
        setBer(Set.univ, p)] ≤
      Var[fun S => f (fun j => P.observed s (s + k) t S j); setBer(Set.univ, p)] := by
  have hf' (M T : ℕ) : ∫ y, f y.1 ∂simplifiedLaw (s + k) d p M T = M := by
    have key (T' : ℕ) (h : 1 ≤ M ∨ ¬ Population.Exceptional s k T') :
        ∫ y, f y.1 ∂simplifiedLaw (s + k) d p M T' = M := by
      obtain ⟨N, Q, hQ, hQ'⟩ := Population.exists_population hs hk M T' h
      have h1 := Q.integral_simplified (p := p) (s := s) (g := s + k) (t := t) (d := d) hd ht
        fun y => f y.1
      rw [hQ, hQ'] at h1
      exact h1.symm.trans ((hf N Q).trans (by rw [hQ]))
    have h0 (T' : ℕ) : ∫ y, f y.1 ∂simplifiedLaw (s + k) d p M T' =
        ∫ w, f w ∂countLaw (s + k) d p M :=
      (measurePreserving_fst (μ := countLaw (s + k) d p M) (ν := Bin(T', p))).hasLaw.integral_comp
        (measurable_of_countable f).aestronglyMeasurable
    rw [h0, ← h0 0]
    exact key 0 (.inr (by simp [Population.Exceptional]))
  have h := variance_le_of_unbiased (g := s + k) (d := d) hp hdg (T := P.numOutside s (s + k))
    (f := fun y => f y.1) (fun M _ => hf' M _) (M := P.numRelationships s (s + k))
    (.inl (by simpa using hf' 0 (P.numOutside s (s + k))))
  rw [← P.variance_simplified (t := t) hd ht, ← P.variance_simplified (t := t) hd ht] at h
  simp only [Population.total_simplified] at h
  exact h

/-- **Section 4** (`s4:N-known`). When the population size `N` is known, unbiased estimators can be
based on `(s + k) M + T = N`: the variable `z` is binomial, `z / p` is an unbiased estimator of `T`,
and `(N - z / p) / (s + k)` is an unbiased estimator of `M`, with variance
`T (1 - p) / (p (s + k) ^ 2)`; it is independent of `M̂`. -/
theorem known_size (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    (s + k) * P.numRelationships s (s + k) + P.numOutside s (s + k) = Fintype.card V ∧
    HasLaw (P.sampledOutside s (s + k)) Bin(P.numOutside s (s + k), p) setBer(Set.univ, p) ∧
    ∫ S, (P.sampledOutside s (s + k) S : ℝ) / p ∂setBer(Set.univ, p) = P.numOutside s (s + k) ∧
    ∫ S, ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ)
        ∂setBer(Set.univ, p) = P.numRelationships s (s + k) ∧
    Var[fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ);
        setBer(Set.univ, p)] =
      P.numOutside s (s + k) * (1 - p) / (p * (s + k : ℕ) ^ 2) ∧
    IndepFun (fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)))
      (fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ))
      setBer(Set.univ, p) := by
  have hz := P.hasLaw_sampledOutside (s := s) (g := s + k) p
  have hN := P.mul_numRelationships_add_numOutside s (s + k)
  have hN' : ((s + k : ℕ) : ℝ) * P.numRelationships s (s + k) + P.numOutside s (s + k) =
      Fintype.card V := by exact_mod_cast hN
  have hg : ((s + k : ℕ) : ℝ) ≠ 0 := by positivity
  have hEz : ∫ S, (P.sampledOutside s (s + k) S : ℝ) / p ∂setBer(Set.univ, p) =
      P.numOutside s (s + k) := by
    rw [integral_div, Population.integral_natCast p hz, mul_div_cancel_right₀ _ hp.ne']
  refine ⟨hN, hz, hEz, ?_, ?_, ?_⟩
  · rw [integral_div, integral_sub (integrable_const _) (integrable_of_finite' _), hEz,
      integral_const,
      probReal_univ, one_smul, ← hN', add_sub_cancel_right, mul_div_cancel_left₀ _ hg]
  · have h1 : (fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ)) =
        fun S => (Fintype.card V : ℝ) / (s + k : ℕ) -
          (1 / (p * (s + k : ℕ))) * (P.sampledOutside s (s + k) S : ℝ) := by
      ext S; field_simp
    rw [h1, variance_const_sub (Measurable.of_discrete.aestronglyMeasurable), variance_const_mul,
      Population.variance_natCast p hz]
    field_simp
  · have hi := (P.indepFun_observed_sampledOutside (s := s) (g := s + k) (t := s) (d := 1) p le_rfl
      (.inl le_rfl)).comp
      (φ := fun w => ((∑ j, w j : ℕ) : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)))
      (ψ := fun z : ℕ => ((Fintype.card V : ℝ) - z / p) / (s + k : ℕ))
      (measurable_of_countable _) (measurable_of_countable _)
    have e : (fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k))) =
        (fun w => ((∑ j, w j : ℕ) : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k))) ∘
          fun S (j : Finset.Icc 1 (s + k)) => P.observed s (s + k) s S j := by
      ext S
      rw [← Population.total_simplified]
      rfl
    rw [e]
    exact hi

/-- **Section 4** (`s4:N-known-mvu`). When the population size is known, `M̂_{sk}` and the estimator
of its variance need not have minimum variance: for the populations of `s + k` individuals,
`(N - z / p) / (s + k)` and its multiple are unbiased, based on the simplified set of data, and have
a smaller variance at the population that is one relationship. -/
theorem known_size_not_minimum (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ,
      (∀ Q : Population (Fin (s + k)) k,
        ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k) ∧
        ∫ S, f (Q.simplified s (s + k) s 1 S) *
          ((1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)))
          ∂setBer(Set.univ, p) =
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)]) ∧
      ∃ Q : Population (Fin (s + k)) k,
        Var[fun S => f (Q.simplified s (s + k) s 1 S); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] ∧
        Var[fun S => f (Q.simplified s (s + k) s 1 S) *
            ((1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k))); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
            (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] := by
  set c : ℝ := (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) with hc
  have hc0 : 0 < c := by
    refine div_pos (pow_pos (sub_pos.2 hp1) _) ?_
    rw [← tailProb_one]; exact tailProb_pos hp0 (by omega)
  have hvarhat (Q : Population (Fin (s + k)) k) :
      Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] = Q.numRelationships s (s + k) * c := by
    rw [variance_Mhat Q hp0 hs, mul_div_assoc]
  refine ⟨fun y => (((s + k : ℕ) : ℝ) - y.2 / p) / (s + k : ℕ), fun Q => ?_, ?_⟩
  · have h := (known_size Q hp0 hs).2.2.2.1
    rw [Fintype.card_fin] at h
    refine ⟨h, ?_⟩
    rw [integral_mul_const, hvarhat]
    exact congrArg (· * c) h
  · obtain ⟨N, Q, hQ, hQ'⟩ := Population.exists_population (s := s) hs hk 1 0 (.inl le_rfl)
    have hN := Q.mul_numRelationships_add_numOutside s (s + k)
    rw [hQ, hQ', Fintype.card_fin, mul_one, add_zero] at hN
    subst hN
    refine ⟨Q, ?_⟩
    have h0 : Var[fun S => (((s + k : ℕ) : ℝ) - Q.sampledOutside s (s + k) S / p) / (s + k : ℕ);
        setBer(Set.univ, p)] = 0 := by
      have h := (known_size Q hp0 hs).2.2.2.2.1
      rw [Fintype.card_fin, hQ'] at h
      rw [h]; simp
    have h1 : Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) /
        (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] = c := by
      rw [hvarhat, hQ, Nat.cast_one, one_mul]
    refine ⟨by rw [h1]; exact lt_of_eq_of_lt h0 hc0, ?_⟩
    simp_rw [mul_div_assoc _ ((1 - (p : ℝ)) ^ (s + k)), ← hc]
    rw [variance_mul_const, variance_mul_const, h1]
    refine lt_of_eq_of_lt ?_ (mul_pos hc0 (pow_pos hc0 2))
    exact (congrArg (· * c ^ 2) h0).trans (zero_mul _)

end Goodman1961
