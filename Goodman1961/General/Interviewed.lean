module

public import Goodman1961.Population
public import Goodman1961.Basic.Probability.BernoulliSet
public import Goodman1961.External.HodgesLehmann1950.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: the expected number of individuals interviewed

An individual is interviewed in an `s` stage sample when he, or one of the individuals who name him
directly or indirectly in `s` steps or less, is in the initial sample. The expected number of
individuals interviewed is thus a function of the influence scores, and by convexity it is at most
`N (1 - (1 - p) ^ (c_{sk} + 1))` (Theorem 3), with equality for some populations of each large size.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : I} (P : Population V k)

/-- An individual is interviewed unless neither he nor any of the individuals who name him directly
or indirectly is in the initial sample. -/
lemma measureReal_mem_interviewed (s : ℕ) (j : V) :
    setBer(Set.univ, p).real {S : Set V | j ∈ P.interviewed S s} =
      1 - (1 - (p : ℝ)) ^ (P.influence s j + 1) := by
  let B : Finset V := {i | j ∈ P.within s i}
  have hB : #B = P.influence s j + 1 := by
    have h : B = insert j ({i | i ≠ j ∧ j ∈ P.within s i} : Finset V) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [B, P.self_mem_within]
      · simp [B, hi]
    rw [h, Finset.card_insert_of_notMem (by simp), Population.influence]
  have h0 : setBer(Set.univ, p).real {S : Set V | ((B : Set V) ∩ S).ncard = 0} =
      (1 - (p : ℝ)) ^ #B := by
    rw [(hasLaw_ncard_inter B p).measureReal_eq (p := fun m => m = 0) .of_discrete]
    change Bin(#B, p).real {0} = _
    rw [binomial_real_singleton]
    simp
  have hc : {S : Set V | j ∈ P.interviewed S s} =
      {S : Set V | ((B : Set V) ∩ S).ncard = 0}ᶜ := by
    ext S
    rw [Set.mem_ofPred_eq, P.mem_interviewed_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.ncard_eq_zero (Set.toFinite _), ← ne_eq, Set.ne_empty_iff_nonempty]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by simpa [B] using h, hi⟩,
      fun ⟨i, h, hi⟩ => ⟨i, hi, by simpa [B] using h⟩⟩
  rw [hc, measureReal_compl .of_discrete, h0, hB]
  simp

/-- An influence score counts individuals other than the one it is about. -/
lemma influence_lt (s : ℕ) (j : V) : P.influence s j < Fintype.card V := by
  refine Finset.card_lt_univ_of_notMem (x := j) ?_
  simp

/-- Sums over the individuals of a function of the influence score, by influence score. -/
lemma sum_comp_influence (s : ℕ) (F : ℕ → ℝ) :
    ∑ j, F (P.influence s j) = Fintype.card V *
      ∑ i ∈ Finset.range (Fintype.card V), F i * P.influenceProportion s i := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hN : (Fintype.card V : ℝ) ≠ 0 := by simp
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (Fintype.card V))
    (g := P.influence s) fun j _ => Finset.mem_range.2 (influence_lt P s j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
    nsmul_eq_mul, Population.influenceProportion]
  field_simp

/-- The proportions `b_{sk}(i)` are nonnegative. -/
lemma influenceProportion_nonneg (s i : ℕ) : 0 ≤ P.influenceProportion s i := by
  unfold Population.influenceProportion; positivity

/-- The proportions of the influence scores sum to one. -/
private lemma sum_influenceProportion_aux [Nonempty V] (s : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion s i = 1 := by
  have h := sum_comp_influence P s fun _ => 1
  have hN : (Fintype.card V : ℝ) ≠ 0 := by simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  exact mul_left_cancel₀ hN (h.symm.trans (mul_one _).symm)

/-- **Section 4** (`s4:interview`). The expected number of individuals interviewed in an `s` stage
`k` name snowball sample is
`N ∑_i [1 - (1 - p) ^ (i + 1)] b_{sk}(i) = N {1 - ∑_i (1 - p) ^ (i + 1) b_{sk}(i)}`, where
`b_{sk}(i)` is the proportion of the individuals whose influence score is `i`. -/
theorem integral_interviewed (s : ℕ) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ (i + 1)) * P.influenceProportion s i ∧
      ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ (i + 1) * P.influenceProportion s i) := by
  have h1 : ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
      ∑ j, (1 - (1 - (p : ℝ)) ^ (P.influence s j + 1)) := by
    have h : ∀ S : Set V, ((P.interviewed S s).ncard : ℝ) =
        ∑ j, {S : Set V | j ∈ P.interviewed S s}.indicator 1 S := by
      intro S
      classical
      rw [Set.ncard_eq_toFinset_card']
      simp [Set.indicator_apply, Set.toFinset]
    simp_rw [h]
    rw [integral_finsetSum _ fun j _ => integrable_of_finite' _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_one .of_discrete, measureReal_mem_interviewed]
  have h2 := h1.trans (sum_comp_influence P s fun i => 1 - (1 - (p : ℝ)) ^ (i + 1))
  refine ⟨h2, h2.trans ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, sum_influenceProportion_aux]

/-- **Section 4** (`s4:sum-b`). The proportions `b_{sk}(i)` sum to one. -/
theorem sum_influenceProportion [Nonempty V] (s : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion s i = 1 :=
  sum_influenceProportion_aux P s

/-- If `b_{sk}(c) = 1`, the other proportions are zero. -/
lemma influenceProportion_eq_zero_of_eq_one [Nonempty V] {s c i : ℕ}
    (h : P.influenceProportion s c = 1) (hc : c ∈ Finset.range (Fintype.card V))
    (hi : i ∈ Finset.range (Fintype.card V)) (hic : i ≠ c) : P.influenceProportion s i = 0 := by
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, c}) (t := Finset.range (Fintype.card V))
    (f := P.influenceProportion s) (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hc))
    fun j _ _ => influenceProportion_nonneg P s j
  rw [Finset.sum_pair hic, h, sum_influenceProportion P s] at h2
  exact le_antisymm (by linarith) (influenceProportion_nonneg P s i)

omit [Fintype V] in
/-- An individual names directly or indirectly, in `s` steps or less, at most `k + ⋯ + k ^ s`
others: there are at most `k ^ t` individuals on step `t`. -/
private lemma card_within_erase_le (i : V) (s : ℕ) : #((P.within s i).erase i) ≤ geomSum s k := by
  have hstep : ∀ t, #(P.step i t) ≤ k ^ t := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      calc #(P.step i (t + 1)) ≤ ∑ u ∈ P.step i t, #(P.names u) := Finset.card_biUnion_le
        _ = #(P.step i t) * k := by simp [P.card_names]
        _ ≤ k ^ (t + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right k ih
  have hsub : (P.within s i).erase i ⊆ (Finset.Icc 1 s).biUnion (P.step i) := by
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨t, ht, hj⟩ := P.mem_within.1 hj
    refine Finset.mem_biUnion.2 ⟨t, Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero ?_, ht⟩, hj⟩
    rintro rfl
    exact hne (by simpa using hj)
  calc #((P.within s i).erase i) ≤ #((Finset.Icc 1 s).biUnion (P.step i)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.Icc 1 s, #(P.step i t) := Finset.card_biUnion_le
    _ ≤ geomSum s k := Finset.sum_le_sum fun t _ => hstep t

/-- The sum of the influence scores is the number of pairs of different individuals the first of
whom names the second directly or indirectly. -/
private lemma sum_influence_le (s : ℕ) :
    ∑ j, P.influence s j ≤ Fintype.card V * geomSum s k := by
  calc ∑ j, P.influence s j = ∑ i, #((P.within s i).erase i) := by
        simp only [Population.influence, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext j
        simp [ne_comm]
    _ ≤ ∑ _i : V, geomSum s k := Finset.sum_le_sum fun i _ => card_within_erase_le P i s
    _ = Fintype.card V * geomSum s k := by simp

/-- **Section 4** (`s4:sum-ib`). The mean influence score is at most
`c_{sk} = k + k ^ 2 + ⋯ + k ^ s`. -/
theorem sum_mul_influenceProportion_le (s : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), i * P.influenceProportion s i ≤ geomSum s k := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hN : (0 : ℝ) < Fintype.card V := by simp [Fintype.card_pos]
  refine le_of_mul_le_mul_left ?_ hN
  rw [← sum_comp_influence P s fun i => (i : ℝ)]
  exact_mod_cast sum_influence_le P s

/-- The step of the proofs of Theorems 2 and 3 that uses the convexity of `-log x`: for proportions
`b(i)` with `∑ b(i) = 1` and `∑ i b(i) ≤ c`, `log E {(1 - p) ^ i} ≥ E {i} log (1 - p)`, so
`∑ (1 - p) ^ i b(i) ≥ (1 - p) ^ c`. -/
lemma pow_le_sum_pow_mul {n c : ℕ} {b : ℕ → ℝ} (hb : ∀ i ∈ Finset.range n, 0 ≤ b i)
    (h1 : ∑ i ∈ Finset.range n, b i = 1) (hc : ∑ i ∈ Finset.range n, i * b i ≤ c) (p : I) :
    (1 - (p : ℝ)) ^ c ≤ ∑ i ∈ Finset.range n, (1 - (p : ℝ)) ^ i * b i := by
  rcases (sub_nonneg.2 p.2.2 : (0 : ℝ) ≤ 1 - p).eq_or_lt with hq | hq
  · -- `p = 1`: only the terms `i = 0` count, and `b(0) = 1` if `c = 0`.
    rw [← hq]
    have hnn : ∀ i ∈ Finset.range n, 0 ≤ (0 : ℝ) ^ i * b i := fun i hi =>
      mul_nonneg (pow_nonneg le_rfl i) (hb i hi)
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · have h0 : ∀ i ∈ Finset.range n, (i : ℝ) * b i = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
          mul_nonneg (Nat.cast_nonneg i) (hb i hi)).1 (le_antisymm (by simpa using hc) ?_)
        exact Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg i) (hb i hi)
      rw [pow_zero, ← h1]
      refine Finset.sum_le_sum fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · rw [(mul_eq_zero.1 (h0 i hi)).resolve_left (by exact_mod_cast hi0.ne'), mul_zero]
    · rw [zero_pow hc0.ne']
      exact Finset.sum_nonneg hnn
  have h2 := External.HodgesLehmann1950.mean_log_le_log_mean (x := fun i => (1 - (p : ℝ)) ^ i)
    hb h1 fun i _ => pow_pos hq i
  have h3 : ∑ i ∈ Finset.range n, b i * Real.log ((1 - (p : ℝ)) ^ i) =
      (∑ i ∈ Finset.range n, i * b i) * Real.log (1 - (p : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow]; ring
  have h4 : c * Real.log (1 - (p : ℝ)) ≤
      (∑ i ∈ Finset.range n, i * b i) * Real.log (1 - (p : ℝ)) :=
    mul_le_mul_of_nonpos_right hc (Real.log_nonpos hq.le (by linarith [p.2.1]))
  -- The mean of `(1 - p) ^ i` is positive, since the proportions sum to one.
  have hpos : 0 < ∑ i ∈ Finset.range n, b i * (1 - (p : ℝ)) ^ i := by
    refine (Finset.sum_nonneg fun i hi => mul_nonneg (hb i hi) (pow_pos hq i).le).lt_of_ne ?_
    intro h0
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hb i hi) (pow_pos hq i).le).1 h0.symm
    rw [Finset.sum_eq_zero fun i hi =>
      (mul_eq_zero.1 (h5 i hi)).resolve_right (pow_pos hq i).ne'] at h1
    exact zero_ne_one h1
  simp_rw [mul_comm ((1 - (p : ℝ)) ^ _)]
  rw [← Real.log_le_log_iff (pow_pos hq _) hpos, Real.log_pow]
  exact h4.trans (h3.symm.le.trans h2)

/-- **Theorem 3** (`thm:3`), the bound: the expected number of individuals interviewed is at most
`N (1 - (1 - p) ^ (c_{sk} + 1))`, for every population. -/
theorem integral_interviewed_le (s : ℕ) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) ≤
      Fintype.card V * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1)) := by
  rw [(integral_interviewed P s).2]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (Nat.cast_nonneg _)
  have h := pow_le_sum_pow_mul (fun i _ => influenceProportion_nonneg P s i)
    (sum_influenceProportion P s) (sum_mul_influenceProportion_le P s) p
  calc (1 - (p : ℝ)) ^ (geomSum s k + 1) = (1 - p) * (1 - (p : ℝ)) ^ geomSum s k := pow_succ' _ _
    _ ≤ (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
        (1 - (p : ℝ)) ^ i * P.influenceProportion s i :=
      mul_le_mul_of_nonneg_left h (sub_nonneg.2 p.2.2)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- **Section 4** (`s4:attained`). The bound of Theorem 3 is attained whenever `b_{sk}(c_{sk}) = 1`.
-/
theorem integral_interviewed_eq_of_influenceProportion
    (h : P.influenceProportion s (geomSum s k) = 1) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
      Fintype.card V * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1)) := by
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp [Population.influenceProportion] at h
  have hN : (Fintype.card V : ℝ) ≠ 0 := by simp
  have hall : ∀ j, P.influence s j = geomSum s k := by
    unfold Population.influenceProportion at h
    rw [div_eq_one_iff_eq hN, Nat.cast_inj, Finset.card_eq_iff_eq_univ,
      Finset.filter_eq_self] at h
    exact fun j => h j (Finset.mem_univ j)
  rw [(integral_interviewed P s).1, ← sum_comp_influence P s fun i => 1 - (1 - (p : ℝ)) ^ (i + 1)]
  simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section Attainment

/-- The population of the layers `ZMod n`, each a copy of `ZMod m`, in which the individual `x` of a
layer names the individuals `k x, k x + 1, …, k x + k - 1` of the next layer. -/
private def layered (n m k : ℕ) (hn : 1 < n) (hk : k ≤ m) :
    Population (ZMod n × ZMod m) k where
  names v := (Finset.range k).image fun r : ℕ => (v.1 + 1, (k : ZMod m) * v.2 + r)
  notMem_names v h := by
    have : Fact (1 < n) := ⟨hn⟩
    obtain ⟨r, -, h⟩ := Finset.mem_image.1 h
    exact one_ne_zero (add_eq_left.1 (congrArg Prod.fst h))
  card_names v := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r hr r' hr' h
    simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel (congrArg Prod.snd h))
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1

/-- On step `t` from `x` are the individuals `k ^ t x, …, k ^ t x + k ^ t - 1`, `t` layers
further. -/
private lemma mem_step_layered {n m k : ℕ} (hn : 1 < n) (hk : k ≤ m) (v w : ZMod n × ZMod m)
    (t : ℕ) : w ∈ (layered n m k hn hk).step v t ↔
      w.1 = v.1 + t ∧ ∃ r < k ^ t, w.2 = (k ^ t : ℕ) * v.2 + (r : ℕ) := by
  induction t generalizing w with
  | zero => simp [Prod.ext_iff]
  | succ t ih =>
    rw [Population.mem_step_succ]
    constructor
    · rintro ⟨u, hu, hw⟩
      obtain ⟨h1, r, hr, h2⟩ := (ih u).1 hu
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hw
      rw [Finset.mem_range] at hr'
      refine ⟨by rw [h1]; push_cast; ring, k * r + r', ?_, ?_⟩
      · calc k * r + r' < k * (r + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ k * k ^ t := Nat.mul_le_mul_left k hr
          _ = k ^ (t + 1) := (pow_succ' k t).symm
      · rw [h2]; push_cast; ring
    · rintro ⟨h1, r, hr, h2⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hr
      refine ⟨(v.1 + t, (k ^ t : ℕ) * v.2 + (r / k : ℕ)), (ih _).2 ⟨rfl, r / k, ?_, rfl⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
      · refine Finset.mem_image.2 ⟨r % k, Finset.mem_range.2 (Nat.mod_lt _ hk0), ?_⟩
        refine Prod.ext ?_ ?_
        · rw [h1]; push_cast; ring
        · have h3 : (r : ZMod m) = k * (r / k : ℕ) + (r % k : ℕ) := by
            exact_mod_cast congrArg (Nat.cast : ℕ → ZMod m) (Nat.div_add_mod r k).symm
          rw [h2, h3]; push_cast; ring

/-- For `q ≤ m`, each residue `x` modulo `m` is of the form `q y + r` with `0 ≤ r < q` for exactly
`q` residues `y`: the quotients by `q` of the numbers `x, x + m, …, x + (q - 1) m`. -/
private lemma card_filter_mul_add_eq {m q : ℕ} [NeZero m] (hq : q ≤ m) (x : ZMod m) :
    #{y : ZMod m | ∃ r < q, x = (q : ZMod m) * y + (r : ℕ)} = q := by
  have hlt : ∀ i < q, (x.val + i * m) / q < m := fun i hi => by
    refine Nat.div_lt_of_lt_mul ?_
    calc x.val + i * m < (i + 1) * m := by have := x.val_lt; rw [add_mul, one_mul]; omega
      _ ≤ q * m := Nat.mul_le_mul_right m hi
  have h : ({y : ZMod m | ∃ r < q, x = (q : ZMod m) * y + (r : ℕ)} : Finset (ZMod m)) =
      (Finset.range q).image fun i => (((x.val + i * m) / q : ℕ) : ZMod m) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, hx⟩
      have h1 : q * y.val + r < q * m := by
        calc q * y.val + r < q * (y.val + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ q * m := Nat.mul_le_mul_left q y.val_lt
      have h2 : x.val = (q * y.val + r) % m := by
        rw [← ZMod.val_natCast, hx]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val]
      refine ⟨(q * y.val + r) / m, Nat.div_lt_of_lt_mul (by rwa [mul_comm m]), ?_⟩
      rw [h2, mul_comm _ m, Nat.mod_add_div, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr,
        add_zero, ZMod.natCast_zmod_val]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(x.val + i * m) % q, Nat.mod_lt _ (by omega), ?_⟩
      have h1 := congrArg (Nat.cast : ℕ → ZMod m) (Nat.div_add_mod (x.val + i * m) q)
      rw [Nat.cast_add, Nat.cast_mul] at h1
      rw [h1]
      simp
  rw [h, Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ i < q, ∀ j < q, i < j → (x.val + i * m) / q < (x.val + j * m) / q := by
    intro i _ j _ hij
    refine Nat.lt_of_succ_le ?_
    rw [Nat.succ_eq_add_one, ← Nat.add_div_right _ (by omega : 0 < q)]
    refine Nat.div_le_div_right ?_
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hij)
    rw [Nat.succ_eq_add_one, add_mul, one_mul] at this
    omega
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hij
  rw [Nat.mod_eq_of_lt (hlt i hi), Nat.mod_eq_of_lt (hlt j hj)] at h1
  rcases lt_trichotomy i j with h2 | h2 | h2
  · exact absurd h1 (key i hi j hj h2).ne
  · exact h2
  · exact absurd h1 (key j hj i hi h2).ne'

/-- With more than `s + 1` layers of at least `k ^ s` individuals, each individual is reached in `t`
steps by `k ^ t` individuals of the layer that is `t` layers before his, for each `t ≤ s`. -/
private lemma influence_layered {n m k s : ℕ} [NeZero n] [NeZero m] (hn : 1 < n) (hk : k ≤ m)
    (hsn : s < n) (hm : ∀ t ≤ s, k ^ t ≤ m) (v : ZMod n × ZMod m) :
    (layered n m k hn hk).influence s v = geomSum s k := by
  have hne : ∀ t t' : ℕ, t ≤ s → t' ≤ s → (t : ZMod n) = t' → t = t' := by
    intro t t' ht ht' h
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  have h : ({j | j ≠ v ∧ v ∈ (layered n m k hn hk).within s j} : Finset (ZMod n × ZMod m)) =
      (Finset.Icc 1 s).biUnion fun t => ({v.1 - (t : ZMod n)} : Finset (ZMod n)) ×ˢ
        ({y : ZMod m | ∃ r < k ^ t, v.2 = (k ^ t : ℕ) * y + (r : ℕ)} : Finset (ZMod m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Population.mem_within,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_product, Finset.mem_singleton,
      mem_step_layered, eq_sub_iff_add_eq]
    constructor
    · rintro ⟨hj, t, ht, h1, r, hr, h2⟩
      refine ⟨t, ⟨Nat.pos_of_ne_zero ?_, ht⟩, h1.symm, r, hr, h2⟩
      rintro rfl
      obtain rfl : r = 0 := by simpa using hr
      exact hj (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
    · rintro ⟨t, ⟨ht1, ht⟩, h1, r, hr, h2⟩
      refine ⟨?_, t, ht, h1.symm, r, hr, h2⟩
      rintro rfl
      have := hne t 0 ht s.zero_le (by simpa using h1)
      omega
  rw [Population.influence, h, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_filter_mul_add_eq (hm t (Finset.mem_Icc.1 ht).2) v.2
  · intro t ht t' ht' htt'
    refine Finset.disjoint_left.2 fun j hj hj' => htt' ?_
    rw [Finset.mem_product, Finset.mem_singleton] at hj hj'
    exact hne t t' (Finset.mem_Icc.1 ht).2 (Finset.mem_Icc.1 ht').2
      (sub_right_injective (hj.1.symm.trans hj'.1))

variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

omit [Fintype V] [Fintype U] in
/-- When a population is a part of another that keeps the answers of its individuals, so are those
within `s` steps of its individuals. -/
private lemma within_map_part {P : Population V k} {Q : Population U k} (f : V ↪ U)
    (hf : ∀ i, Q.names (f i) = (P.names i).map f) (s : ℕ) (i : V) :
    Q.within s (f i) = (P.within s i).map f := by
  induction s with
  | zero => simp
  | succ s ih =>
    ext u
    simp only [Population.within_succ', ih, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, hu⟩)
      · exact ⟨v, .inl hv, rfl⟩
      · rw [hf, Finset.mem_map] at hu
        obtain ⟨w, hw, rfl⟩ := hu
        exact ⟨w, .inr ⟨v, hv, hw⟩, rfl⟩
    · rintro ⟨w, hw | ⟨v, hv, hw⟩, rfl⟩
      · exact .inl ⟨w, hw, rfl⟩
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, by rw [hf]; exact Finset.mem_map_of_mem f hw⟩

/-- When no individual outside a part of the population reaches an individual of this part, his
influence score is the one that he has in the part. -/
private lemma influence_map_part {P : Population V k} {Q : Population U k} (f : V ↪ U)
    (hf : ∀ i, Q.names (f i) = (P.names i).map f) (s : ℕ) (i : V)
    (h : ∀ u, f i ∈ Q.within s u → ∃ v, f v = u) : Q.influence s (f i) = P.influence s i := by
  rw [Population.influence, Population.influence, ← Finset.card_map f]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨hne, hu⟩
    obtain ⟨v, rfl⟩ := h u hu
    rw [within_map_part f hf, Finset.mem_map' f] at hu
    exact ⟨v, ⟨fun hv => hne (congrArg f hv), hu⟩, rfl⟩
  · rintro ⟨v, ⟨hne, hv⟩, rfl⟩
    rw [within_map_part f hf, Finset.mem_map' f]
    exact ⟨f.injective.ne hne, hv⟩

/-- A population in which every influence score is `c`, on `N` individuals with any labels, gives
one on `Fin N`. -/
private lemma exists_fin_influence {c : ℕ} (P : Population V k) (h : ∀ i, P.influence s i = c) :
    ∃ Q : Population (Fin (Fintype.card V)) k, ∀ i, Q.influence s i = c := by
  let e := Fintype.equivFin V
  let Q : Population (Fin (Fintype.card V)) k :=
    { names := fun i => (P.names (e.symm i)).map e.toEmbedding
      notMem_names := fun i => by simp [Finset.mem_map_equiv, P.notMem_names]
      card_names := fun i => by simp [P.card_names] }
  refine ⟨Q, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [← h j]
  exact influence_map_part (P := P) (Q := Q) e.toEmbedding (fun i => by simp [Q]) s j
    fun u _ => e.surjective u

/-- Two populations in which every influence score is `c` give one, in which the individuals of each
do not name those of the other. -/
private lemma exists_sum_influence {c : ℕ} (P : Population V k) (P' : Population W k)
    (h : ∀ i, P.influence s i = c) (h' : ∀ i, P'.influence s i = c) :
    ∃ Q : Population (V ⊕ W) k, ∀ i, Q.influence s i = c := by
  let Q : Population (V ⊕ W) k :=
    { names := Sum.elim (fun i => (P.names i).map .inl) (fun i => (P'.names i).map .inr)
      notMem_names := by rintro (i | i) <;> simp [P.notMem_names, P'.notMem_names]
      card_names := by rintro (i | i) <;> simp [P.card_names, P'.card_names] }
  have hP : ∀ i, Q.names (Function.Embedding.inl i) = (P.names i).map .inl := fun _ => rfl
  have hP' : ∀ i, Q.names (Function.Embedding.inr i) = (P'.names i).map .inr := fun _ => rfl
  refine ⟨Q, ?_⟩
  rintro (i | i)
  · rw [← h i]
    refine influence_map_part .inl hP s i ?_
    rintro (u | u) hu
    · exact ⟨u, rfl⟩
    · have := within_map_part .inr hP' s u
      rw [show Sum.inr u = Function.Embedding.inr u from rfl, this] at hu
      simp at hu
  · rw [← h' i]
    refine influence_map_part .inr hP' s i ?_
    rintro (u | u) hu
    · have := within_map_part .inl hP s u
      rw [show Sum.inl u = Function.Embedding.inl u from rfl, this] at hu
      simp at hu
    · exact ⟨u, rfl⟩

end Attainment

/-- **Theorem 3** (`thm:3`), attainment. For `N` sufficiently large, some population of `N`
individuals has `b_{sk}(c_{sk}) = 1`: each individual is named directly or indirectly, in `s` steps
or less, by the largest possible number of different individuals. The paper states this and omits
the proof. -/
theorem exists_influenceProportion_eq_one (s k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Population (Fin N) k,
      P.influenceProportion s (geomSum s k) = 1 := by
  -- Layers of at least `K` individuals.
  let K := (k + 1) ^ (s + 1)
  have hK : ∀ t ≤ s + 1, k ^ t ≤ K := fun t ht =>
    (Nat.pow_le_pow_left k.le_succ t).trans (Nat.pow_le_pow_right k.succ_pos ht)
  have hK0 : 0 < K := pow_pos k.succ_pos _
  have hlayered : ∀ n m, s + 2 ≤ n → K ≤ m →
      ∃ P : Population (ZMod n × ZMod m) k, ∀ (_ : NeZero n) (_ : NeZero m) (v : ZMod n × ZMod m),
        P.influence s v = geomSum s k := by
    intro n m hn hm
    have hk : k ≤ m := (pow_one k).symm.le.trans ((hK 1 (by omega)).trans hm)
    refine ⟨layered n m k (by omega) hk, fun _ _ v => ?_⟩
    exact influence_layered _ _ (by omega) (fun t ht => (hK t (by omega)).trans hm) v
  refine ⟨(s + 2) * K + (s + 3) * K + (s + 2) * (s + 2), fun N hN => ?_⟩
  -- `N = (s + 2) a + (s + 3) b` with `a, b ≥ K`.
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hN)
  have hN' : (s + 2) * (s + 2) ≤ N' := by omega
  have hq : s + 2 ≤ N' / (s + 2) := (Nat.le_div_iff_mul_le (by omega)).2 hN'
  have hr : N' % (s + 2) < s + 2 := Nat.mod_lt _ (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hr.le.trans hq)
  have hdiv := Nat.div_add_mod N' (s + 2)
  have hcard : (s + 2) * K + (s + 3) * K + N' =
      (s + 2) * (K + d) + (s + 3) * (K + N' % (s + 2)) := by
    rw [hd] at hdiv
    generalize N' % (s + 2) = r at *
    rw [← hdiv]
    ring
  have : NeZero (K + d) := ⟨by omega⟩
  have : NeZero (K + N' % (s + 2)) := ⟨by omega⟩
  obtain ⟨P, hP⟩ := hlayered (s + 2) (K + d) le_rfl (by omega)
  obtain ⟨P', hP'⟩ := hlayered (s + 3) (K + N' % (s + 2)) (by omega) (by omega)
  obtain ⟨Q, hQ⟩ := exists_sum_influence P P' (hP inferInstance inferInstance)
    (hP' inferInstance inferInstance)
  obtain ⟨R, hR⟩ := exists_fin_influence Q hQ
  have hc : Fintype.card (ZMod (s + 2) × ZMod (K + d) ⊕ ZMod (s + 3) × ZMod (K + N' % (s + 2))) =
      (s + 2) * K + (s + 3) * K + N' := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
    exact hcard.symm
  rw [← hc]
  refine ⟨R, ?_⟩
  rw [Population.influenceProportion, Finset.filter_true_of_mem fun i _ => hR i,
    Finset.card_univ]
  refine div_self (Nat.cast_ne_zero.2 ?_)
  rw [Fintype.card_fin, hc]
  have : 0 < (s + 2) * K := by positivity
  omega

/-- **Theorem 3** (`thm:3`). When `s` and `k` are specified integers, the maximum expected number of
individuals interviewed is `N (1 - (1 - p) ^ (c_{sk} + 1))`, for `N` sufficiently large. How large
`N` must be does not depend on `p`. -/
theorem theorem3 (s k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : I,
      IsGreatest {e : ℝ | ∃ P : Population (Fin N) k,
          e = ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p)}
        (N * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1))) := by
  obtain ⟨N₀, h⟩ := exists_influenceProportion_eq_one s k
  refine ⟨N₀, fun N hN p => ⟨?_, ?_⟩⟩
  · obtain ⟨P, hP⟩ := h N hN
    exact ⟨P, by rw [integral_interviewed_eq_of_influenceProportion P hP, Fintype.card_fin]⟩
  · rintro _ ⟨P, rfl⟩
    simpa using integral_interviewed_le P (p := p) s

/-- **Section 4** (`s4:invert`). The value of `p` for which the maximum expected proportion of the
population interviewed is `f`: `p = 1 - (1 - f) ^ (1 / (c_{sk} + 1))`. -/
theorem eq_one_sub_rpow {p f : ℝ} (hp : p ≤ 1) (s k : ℕ)
    (hf : f = 1 - (1 - p) ^ (geomSum s k + 1)) :
    p = 1 - (1 - f) ^ (1 / ((geomSum s k : ℝ) + 1)) := by
  have h : 1 - f = (1 - p) ^ (geomSum s k + 1) := by rw [hf]; ring
  rw [h, one_div, ← Nat.cast_add_one, Real.pow_rpow_inv_natCast (by linarith) (Nat.succ_ne_zero _)]
  ring

end Goodman1961
