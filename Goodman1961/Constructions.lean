module

public import Goodman1961.Population

/-!
# Populations with given numbers of relationships and of other individuals

Which pairs `(M, T)` occur as the number of `s + k` person `s` step `k` direction relationships and
the number of the other individuals of a population: all but the pairs `(0, T)` with `1 ≤ T ≤ k`, and
`(0, k + 1)` when `s = 1`.
-/

@[expose] public section

namespace Goodman1961.Population

/-- The numbers `T ≥ 1` for which no population has `T` individuals and no `s + k` person `s` step
`k` direction relationship: too few individuals to name `k` others, or, when `s = 1`, just enough for
the whole population to be a clique. -/
def Exceptional (s k T : ℕ) : Prop := (1 ≤ T ∧ T ≤ k) ∨ (s = 1 ∧ T = k + 1)

/-- Every pair `(M, T)` with `M ≥ 1`, and every pair `(0, T)` with `T` not exceptional, are the number
of relationships and the number of other individuals of a population. -/
theorem exists_population {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (M T : ℕ)
    (h : 1 ≤ M ∨ ¬ Exceptional s k T) :
    ∃ (N : ℕ) (P : Population (Fin N) k),
      P.numRelationships s (s + k) = M ∧ P.numOutside s (s + k) = T := by
  sorry

/-- No population has an exceptional number of individuals and no relationship. -/
theorem not_exceptional {s k N : ℕ} (hs : 1 ≤ s) (P : Population (Fin N) k)
    (h : P.numRelationships s (s + k) = 0) : ¬ Exceptional s k (P.numOutside s (s + k)) := by
  sorry

end Goodman1961.Population
