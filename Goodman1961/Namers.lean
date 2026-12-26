module

public import Goodman1961.Population

/-!
# Those who name the members of a mutual relationship

In a one name sample, an individual names one other. So the sets of those who name a member of one
or another mutual relationship are disjoint, and each contains the relationship.
-/

@[expose] public section

open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Population V 1}

omit [Fintype V] [DecidableEq V] in
/-- In a one name sample, an individual names one individual. -/
lemma eq_of_mem_names {i u v : V} (hu : u ∈ P.names i) (hv : v ∈ P.names i) : u = v :=
  Finset.card_le_one.1 (P.card_names i).le u hu v hv

/-- The individuals who name a member of `A`. -/
def namers (P : Population V 1) (A : Finset V) : Finset V :=
  Finset.univ.filter fun i => ∃ u ∈ A, u ∈ P.names i

lemma mem_namers {A : Finset V} {i : V} : i ∈ namers P A ↔ ∃ u ∈ A, u ∈ P.names i := by
  simp [namers]

/-- The members of a mutual relationship name a member of it. -/
lemma subset_namers {A : Finset V} (hA : A ∈ P.relationships 1 2) : A ⊆ namers P A := by
  intro i hi
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (P.card_names i ▸ one_pos)
  exact mem_namers.2
    ⟨u, (Population.mem_relationships.1 hA).2.names_subset le_rfl hi hu, hu⟩

/-- The sets of those who name a member of one or another mutual relationship are disjoint. -/
lemma disjoint_namers {A B : Finset V} (hA : A ∈ P.relationships 1 2)
    (hB : B ∈ P.relationships 1 2) (hAB : A ≠ B) : Disjoint (namers P A) (namers P B) := by
  refine Finset.disjoint_left.2 fun i hiA hiB => ?_
  obtain ⟨u, huA, hu⟩ := mem_namers.1 hiA
  obtain ⟨v, hvB, hv⟩ := mem_namers.1 hiB
  exact hAB (Population.eq_of_mem_relationships hA hB huA (eq_of_mem_names hv hu ▸ hvB))

end Goodman1961
