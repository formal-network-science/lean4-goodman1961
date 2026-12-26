module

public import Goodman1961.General.Estimators

/-!
# Section 4: relationships of `g` persons and `t` steps, and ranked lists

The number `M_{tkg}` of `g` person `t` step `k` direction relationships is estimated from an `s` stage
`k` name snowball sample with the relationships that have `d = max 1 (g - s)` or more individuals in the
initial sample, or one or more when `t ≤ s`. When the individuals rank those they name, a sample gives in
the same way the relationships for the first `h` names, or for any `h` of the `k` ranks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s t g : ℕ} {p : I} (P : Population V k)

/-- **Section 4** (`s4:t-le-s`). An `s` stage sample contains the data of a `t` stage sample, `t ≤ s`:
its random sample and its first `t` stages. -/
theorem determinedByData_mono {α : Type*} (hts : t ≤ s) {F : Population V k → Set V → α}
    (hF : Population.DeterminedByData V k t F) : Population.DeterminedByData V k s F := by
  sorry

/-- **Sections 3 and 4** (`s4:g-est`). Estimation of the number `M_{tkg}` of `g` person `t` step `k`
direction relationships from an `s` stage sample, for any `t`. Let `d ≥ 1` with `t ≤ s` or `g ≤ d + s`.
The number of observed relationships with `d` or more individuals in the sample is determined by the
data; divided by the probability that `d` or more of `g` individuals are in the sample, it is an
unbiased estimator of `M_{tkg}`, with the variance `M_{tkg} (1 - π) / π`. For `t ≤ s` one can take `d = 1`,
and for `t ≥ s`, `d = max 1 (g - s)`. The case `g = t + k` is the estimation of `M_{tk}`. -/
theorem estimate_numRelationships (hp : (0 : ℝ) < p) {d : ℕ} (hd : 1 ≤ d) (hdg : d ≤ g)
    (h : t ≤ s ∨ g ≤ d + s) :
    Population.DeterminedByData V k s (fun P => P.observedAtLeast t g s d) ∧
    ∫ S, (P.observedAtLeast t g s d S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) =
      P.numRelationships t g ∧
    Var[fun S => (P.observedAtLeast t g s d S : ℝ) / tailProb g d p; setBer(Set.univ, p)] =
      P.numRelationships t g * (1 - tailProb g d p) / tailProb g d p := by
  sorry

/-- **Section 4** (`s4:g-eq`). `M_{skg} = M_{g-k,k}` for `1 + k ≤ g ≤ s + k`: starting with an individual of
a `g` person `s` step relationship, the steps `1, …, g - k` include all its individuals. -/
theorem relationships_eq_of_le (hg : 1 + k ≤ g) (hgs : g ≤ s + k) :
    P.relationships s g = P.relationships (g - k) g := by
  sorry

/-- **Section 4** (`s4:g-bound`). A relationship of `s` steps has between `1 + k` and `1 + c_{sk}`
individuals. -/
theorem card_relationship_le {A : Finset V} (hA : A ∈ P.relationships s g) (hs : 1 ≤ s)
    (hne : A.Nonempty) : 1 + k ≤ g ∧ g ≤ 1 + geomSum s k := by
  sorry

/-- **Section 4** (`s4:g-bound-not-attained`). The upper bound `1 + c_{sk}` is not attainable for some
values of `s` and `k`: no population has a relationship of two steps and two directions with
`1 + 2 + 4 = 7` individuals. -/
theorem not_exists_relationship_two_two (N : ℕ) (P : Population (Fin N) 2) :
    P.numRelationships 2 (1 + geomSum 2 2) = 0 := by
  sorry

/-- **Section 4** (`s4:g-one`). For `s = 1`, `g = 1 + k`; for `k = 1`, `g ≤ 1 + s`. Thus
`M_{skg} = M_{g-k,k}` for all `g` between `1 + k` and `1 + c_{sk}` when `s = 1` or `k = 1`. -/
theorem relationships_eq_of_one (hs : 1 ≤ s) (h : s = 1 ∨ k = 1) (hg : 1 + k ≤ g)
    (hgc : g ≤ 1 + geomSum s k) :
    geomSum 1 k = k ∧ geomSum s 1 = s ∧ P.relationships s g = P.relationships (g - k) g := by
  sorry

/-- A population in which each individual, if asked, would list `k` different individuals other than
himself in a specified order. -/
structure RankedPopulation (V : Type*) (k : ℕ) where
  /-- The individual whom an individual lists at each rank. -/
  list : V → Fin k ↪ V
  /-- Nobody lists himself. -/
  list_ne : ∀ i r, list i r ≠ i

namespace RankedPopulation

variable (R : RankedPopulation V k)

omit [Fintype V] in
/-- The population obtained when considering a specified set `H` of `h` of the `k` ranks. -/
def restrict {h : ℕ} (H : Finset (Fin k)) (hH : #H = h) : Population V h where
  names i := H.map (R.list i)
  notMem_names i := by simp [R.list_ne]
  card_names i := by simp [hH]

/-- The population obtained when considering all the individuals listed. -/
def all : Population V k := R.restrict Finset.univ (by simp)

/-- **Section 4** (`s4:ranked`). When the individuals list `k` others in a specified order, the number
`M_{th}` of `t + h` person `t` step `h` direction relationships obtained when considering any specified
set `H` of `h` ranks (the first `h` individuals listed, for instance), `t ≤ s`, can be estimated from an
`s` stage `k` name snowball sample: the estimator is determined by the lists of the individuals
interviewed, and it is unbiased. More generally, this holds for the relationships of `g` persons, and
with `d` as in `estimate_numRelationships`. -/
theorem estimate_restrict (hp : (0 : ℝ) < p) {h : ℕ} {H : Finset (Fin k)} (hH : #H = h) {d : ℕ}
    (hd : 1 ≤ d) (hdg : d ≤ g) (hts : t ≤ s ∨ g ≤ d + s) :
    (∀ (R' : RankedPopulation V k) (S : Set V),
      (∀ i ∈ R.all.interviewed S s, R.list i = R'.list i) →
        (R.restrict H hH).observedAtLeast t g s d S = (R'.restrict H hH).observedAtLeast t g s d S) ∧
    ∫ S, ((R.restrict H hH).observedAtLeast t g s d S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) =
      (R.restrict H hH).numRelationships t g ∧
    Var[fun S => ((R.restrict H hH).observedAtLeast t g s d S : ℝ) / tailProb g d p;
        setBer(Set.univ, p)] =
      (R.restrict H hH).numRelationships t g * (1 - tailProb g d p) / tailProb g d p := by
  sorry

end RankedPopulation

end Goodman1961
