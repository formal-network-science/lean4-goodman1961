module

public import Goodman1961.OneStage.Counts

/-!
# Section 1: binomial sampling and the number of mutual relationships

The initial sample contains each individual with probability `p`, independently of the others. The
ratio of the sample size to the population size has the expected value `p`, and its variance
approaches zero as the population becomes infinite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I}

omit [DecidableEq V] in
/-- **Section 1** (`s1:binomial`). Binomial sampling: each individual is in the sample with
probability `p`, and the events that the different individuals are in the sample are independent. -/
theorem binomial_sampling :
    (∀ i : V, setBer((Set.univ : Set V), p).real {S | i ∈ S} = p) ∧
      iIndepSet (fun i : V => {S : Set V | i ∈ S}) setBer(Set.univ, p) := by
  refine ⟨fun i => setBernoulli_real_mem i p, ?_⟩
  classical
  rw [iIndepSet_iff_meas_biInter fun _ => .of_discrete]
  intro s
  have h := (iIndepFun_inter_fiber (fun i : V => i) p).measure_inter_preimage_eq_mul s
    (sets := fun i => {T : Set V | i ∈ T}) fun _ _ => .of_discrete
  have h1 (i : V) : (fun S : Set V => S ∩ (fun i : V => i) ⁻¹' {i}) ⁻¹' {T : Set V | i ∈ T} =
      {S : Set V | i ∈ S} := by
    ext S; simp
  simp_rw [h1] at h
  exact h

omit [DecidableEq V] in
private lemma hasLaw_ncard : HasLaw (fun S : Set V => S.ncard) Bin(Fintype.card V, p)
    setBer(Set.univ, p) := by
  have h := hasLaw_ncard_inter (Finset.univ : Finset V) p
  simpa only [Finset.coe_univ, Set.univ_inter, Finset.card_univ] using h

omit [DecidableEq V] in
/-- **Section 1** (`s1:ratio`). The ratio of the sample size to the population size has the expected
value `p`, and the variance `p (1 - p) / N`. -/
theorem integral_variance_ratio [Nonempty V] :
    ∫ S, (S.ncard : ℝ) / Fintype.card V ∂setBer((Set.univ : Set V), p) = p ∧
      Var[fun S : Set V => (S.ncard : ℝ) / Fintype.card V; setBer(Set.univ, p)] =
        p * (1 - p) / Fintype.card V := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by simp
  have h1 := Population.integral_natCast p (hasLaw_ncard (V := V) (p := p))
  have h2 := Population.variance_natCast p (hasLaw_ncard (V := V) (p := p))
  refine ⟨by rw [integral_div, h1]; field_simp, ?_⟩
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const, h2]
  field_simp

/-- **Section 1** (`s1:ratio-limit`). The variance of the ratio of the sample size to the population
size approaches zero as the population becomes infinite. -/
theorem tendsto_variance_ratio (p : I) :
    Tendsto (fun N : ℕ => Var[fun S : Set (Fin N) => (S.ncard : ℝ) / N; setBer(Set.univ, p)]) atTop
      (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat ((p : ℝ) * (1 - p))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  have h := (integral_variance_ratio (V := Fin N) (p := p)).2
  rw [Fintype.card_fin] at h
  exact h.symm

/-- **Section 1** (`s1:mutual`). The number `M₁₁` of mutual relationships is the number of
individuals `i` such that `θ i j = θ j i = 1` for some `j > i`. -/
theorem numRelationships_one_two {N : ℕ} (P : Population (Fin N) 1) :
    P.numRelationships 1 2 =
      #(Finset.univ.filter fun i => ∃ j, i < j ∧ j ∈ P.names i ∧ i ∈ P.names j) := by
  have hone (i j : Fin N) (h : j ∈ P.names i) : P.names i = {j} := by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (P.card_names i)
    rw [hc] at h ⊢
    rw [Finset.mem_singleton.1 h]
  symm
  refine Finset.card_bij (fun i _ => insert i (P.names i)) (fun i hi => ?_)
    (fun i hi i' hi' h => ?_)
    fun A hA => ?_
  · obtain ⟨j, hij, h1, h2⟩ := (Finset.mem_filter.1 hi).2
    exact (mem_relationships_one_two P).2 ⟨i, j, hij.ne, by rw [hone i j h1], h1, h2⟩
  · obtain ⟨j, hij, h1, h2⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨j', hij', h1', h2'⟩ := (Finset.mem_filter.1 hi').2
    simp only [hone i j h1, hone i' j' h1'] at h
    have e1 : i ∈ ({i', j'} : Finset (Fin N)) := h ▸ Finset.mem_insert_self _ _
    have e2 : i' ∈ ({i, j} : Finset (Fin N)) := h ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2
    omega
  · obtain ⟨i, j, hij, rfl, h1, h2⟩ := (mem_relationships_one_two P).1 hA
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, h, h1, h2⟩, by rw [hone i j h1]⟩
    · exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, h, h2, h1⟩, by
        rw [hone j i h2, Finset.pair_comm]⟩

end Goodman1961
