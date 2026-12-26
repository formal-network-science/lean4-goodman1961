module

public import Goodman1961.Population

/-!
# Populations with given numbers of relationships and of other individuals

Which pairs `(M, T)` occur as the number of `s + k` person `s` step `k` direction relationships and
the number of the other individuals of a population: all but the pairs `(0, T)` with `1 ≤ T ≤ k`,
and `(0, k + 1)` when `s = 1`.
-/

@[expose] public section

open scoped Finset

namespace Goodman1961.Population

section Pieces

variable {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W] {k s g : ℕ}
  {P : Population V k} {P' : Population W k} {Q : Population U k}

/-- When a population is a part of another that keeps the answers of its individuals, so are the
steps from its individuals. -/
private lemma step_map_embedding (f : V ↪ U) (hf : ∀ i, Q.names (f i) = (P.names i).map f) (i : V)
    (t : ℕ) : Q.step (f i) t = (P.step i t).map f := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext j
    simp only [mem_step_succ, ih, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hj⟩
      rw [hf, Finset.mem_map] at hj
      obtain ⟨v, hv, rfl⟩ := hj
      exact ⟨v, ⟨u, hu, hv⟩, rfl⟩
    · rintro ⟨v, ⟨u, hu, hv⟩, rfl⟩
      exact ⟨f u, ⟨u, hu, rfl⟩, by rw [hf]; exact Finset.mem_map_of_mem f hv⟩

private lemma within_map_embedding (f : V ↪ U) (hf : ∀ i, Q.names (f i) = (P.names i).map f)
    (s : ℕ) (i : V) : Q.within s (f i) = (P.within s i).map f := by
  ext j
  simp only [mem_within, step_map_embedding f hf, Finset.mem_map]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    exact ⟨v, ⟨t, ht, hv⟩, rfl⟩
  · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
    exact ⟨t, ht, v, hv, rfl⟩

private lemma isRelationship_map_embedding (f : V ↪ U)
    (hf : ∀ i, Q.names (f i) = (P.names i).map f) (A : Finset V) :
    Q.IsRelationship s (A.map f) ↔ P.IsRelationship s A := by
  simp [IsRelationship, within_map_embedding f hf]

variable [Fintype U] [Fintype V] [Fintype W]

/-- A relationship that contains an individual of a part of the population is a relationship of
this part. -/
private lemma exists_eq_map_embedding (f : V ↪ U) (hf : ∀ i, Q.names (f i) = (P.names i).map f)
    {A : Finset U} (hA : A ∈ Q.relationships s g) {v : V} (hv : f v ∈ A) :
    ∃ B ∈ P.relationships s g, B.map f = A := by
  obtain ⟨hg, hrel⟩ := mem_relationships.1 hA
  have h : (P.within s v).map f = A := by rw [← within_map_embedding f hf, hrel _ hv]
  refine ⟨_, mem_relationships.2 ⟨?_, ?_⟩, h⟩
  · rw [← hg, ← h, Finset.card_map]
  · rw [← isRelationship_map_embedding f hf, h]
    exact hrel

/-- If two disjoint parts of a population keep the answers of their individuals and meet each of its
relationships, its relationships are those of the two parts. -/
private lemma numRelationships_eq_add (hg : 1 ≤ g) (f : V ↪ U)
    (hf : ∀ i, Q.names (f i) = (P.names i).map f) (f' : W ↪ U)
    (hf' : ∀ i, Q.names (f' i) = (P'.names i).map f') (hd : ∀ v w, f v ≠ f' w)
    (hmeet : ∀ A ∈ Q.relationships s g, (∃ v, f v ∈ A) ∨ ∃ w, f' w ∈ A) :
    Q.numRelationships s g = P.numRelationships s g + P'.numRelationships s g := by
  have h : Q.relationships s g =
      (P.relationships s g).map (Finset.mapEmbedding f).toEmbedding ∪
        (P'.relationships s g).map (Finset.mapEmbedding f').toEmbedding := by
    ext A
    simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · intro hA
      rcases hmeet A hA with ⟨v, hv⟩ | ⟨w, hw⟩
      · exact .inl (exists_eq_map_embedding f hf hA hv)
      · exact .inr (exists_eq_map_embedding f' hf' hA hw)
    · rintro (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · obtain ⟨h1, h2⟩ := mem_relationships.1 hB
        exact mem_relationships.2
          ⟨by rw [Finset.card_map, h1], (isRelationship_map_embedding f hf B).2 h2⟩
      · obtain ⟨h1, h2⟩ := mem_relationships.1 hB
        exact mem_relationships.2
          ⟨by rw [Finset.card_map, h1], (isRelationship_map_embedding f' hf' B).2 h2⟩
  rw [numRelationships, h, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  · rfl
  · refine Finset.disjoint_left.2 fun A hA hA' => ?_
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.1 hA
    obtain ⟨C, hC, h⟩ := Finset.mem_map.1 hA'
    have hne : B.Nonempty := by
      rw [← Finset.card_pos, (mem_relationships.1 hB).1]; omega
    obtain ⟨v, hv⟩ := hne
    have : f v ∈ C.map f' := by
      rw [show C.map f' = B.map f from h]; exact Finset.mem_map_of_mem f hv
    obtain ⟨w, -, hw⟩ := Finset.mem_map.1 this
    exact hd v w hw.symm

/-- The population without individuals. -/
private def emptyPopulation (V : Type*) [IsEmpty V] (k : ℕ) : Population V k where
  names := isEmptyElim
  notMem_names := isEmptyElim
  card_names := isEmptyElim

private lemma numRelationships_of_isEmpty [IsEmpty V] (hg : 1 ≤ g) (P : Population V k) :
    P.numRelationships s g = 0 := by
  rw [numRelationships, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  have h := (mem_relationships.1 hA).1
  rw [Finset.eq_empty_of_isEmpty A, Finset.card_empty] at h
  omega

/-- If a part of a population keeps the answers of its individuals and meets each relationship of
the population, the relationships of the population are those of the part. -/
private lemma numRelationships_eq_of_embedding (hg : 1 ≤ g) (f : V ↪ U)
    (hf : ∀ i, Q.names (f i) = (P.names i).map f)
    (hmeet : ∀ A ∈ Q.relationships s g, ∃ v, f v ∈ A) :
    Q.numRelationships s g = P.numRelationships s g := by
  rw [numRelationships_eq_add hg f hf (P' := emptyPopulation Empty k)
    ⟨isEmptyElim, fun x => isEmptyElim x⟩ (fun x => isEmptyElim x) (fun _ x => isEmptyElim x)
    fun A hA => .inl (hmeet A hA), numRelationships_of_isEmpty (V := Empty) hg, add_zero]

private lemma nonempty_of_mem_relationships (hg : 1 ≤ g) {A : Finset V}
    (hA : A ∈ P.relationships s g) : A.Nonempty := by
  rw [← Finset.card_pos, (mem_relationships.1 hA).1]; omega

/-- The population obtained by giving other labels to the individuals. -/
private def relabel (e : V ≃ U) (P : Population V k) : Population U k where
  names i := (P.names (e.symm i)).map e.toEmbedding
  notMem_names i := by simp [Finset.mem_map_equiv, P.notMem_names]
  card_names i := by simp [P.card_names]

omit [DecidableEq U] [DecidableEq W] [Fintype U] [Fintype V] [Fintype W] [DecidableEq V] in
private lemma relabel_names (e : V ≃ U) (P : Population V k) (i : V) :
    (relabel e P).names (e.toEmbedding i) = (P.names i).map e.toEmbedding := by
  simp [relabel]

/-- The union of two populations whose individuals do not name those of the other. -/
private def disjointSum (P : Population V k) (P' : Population W k) : Population (V ⊕ W) k where
  names := Sum.elim (fun i => (P.names i).map .inl) (fun i => (P'.names i).map .inr)
  notMem_names := by rintro (i | i) <;> simp [P.notMem_names, P'.notMem_names]
  card_names := by rintro (i | i) <;> simp [P.card_names, P'.card_names]

/-- A population with one more individual, who names those of `B` and is named by nobody. -/
private def withOutsider (P : Population V k) (B : Finset V) (hB : #B = k) :
    Population (Option V) k where
  names i := i.elim (B.map .some) fun i => (P.names i).map .some
  notMem_names := by rintro (_ | i) <;> simp [P.notMem_names]
  card_names := by rintro (_ | i) <;> simp [P.card_names, hB]

/-- `N` individuals can have `M` relationships of `g` persons and `s` steps. -/
private def Occurs (s k g N M : ℕ) : Prop :=
  ∃ P : Population (Fin N) k, P.numRelationships s g = M

private lemma occurs_of_population (hg : 1 ≤ g) (P : Population V k) :
    Occurs s k g (Fintype.card V) (P.numRelationships s g) :=
  ⟨relabel (Fintype.equivFin V) P, numRelationships_eq_of_embedding hg _ (relabel_names _ P)
    fun A hA => by
      obtain ⟨i, hi⟩ := nonempty_of_mem_relationships hg hA
      exact ⟨(Fintype.equivFin V).symm i, by simpa using hi⟩⟩

private lemma Occurs.add (hg : 1 ≤ g) {N N' M M' : ℕ} (h : Occurs s k g N M)
    (h' : Occurs s k g N' M') : Occurs s k g (N + N') (M + M') := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨P', rfl⟩ := h'
  have h := occurs_of_population (s := s) hg (disjointSum P P')
  rw [numRelationships_eq_add hg (P := P) (P' := P') .inl (fun _ => rfl) .inr (fun _ => rfl)
    (fun _ _ => Sum.inl_ne_inr)] at h
  · simpa using h
  · intro A hA
    obtain ⟨i | i, hi⟩ := nonempty_of_mem_relationships hg hA
    · exact .inl ⟨i, hi⟩
    · exact .inr ⟨i, hi⟩

private lemma Occurs.succ (hg : 1 ≤ g) (hs : 1 ≤ s) (hk : 1 ≤ k) {N M : ℕ} (hN : k ≤ N)
    (h : Occurs s k g N M) : Occurs s k g (N + 1) M := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (n := k) (by simpa using hN)
  have h := occurs_of_population (s := s) hg (withOutsider P B hB)
  rw [numRelationships_eq_of_embedding hg (P := P) .some (fun _ => rfl)] at h
  · simpa using h
  · intro A hA
    obtain ⟨_ | i, hi⟩ := nonempty_of_mem_relationships hg hA
    · obtain ⟨b, hb⟩ : B.Nonempty := by rw [← Finset.card_pos]; omega
      exact ⟨b, (mem_relationships.1 hA).2.names_subset hs hi (Finset.mem_map_of_mem _ hb)⟩
    · exact ⟨i, hi⟩

private lemma Occurs.add_right (hg : 1 ≤ g) (hs : 1 ≤ s) (hk : 1 ≤ k) {N M : ℕ} (hN : k ≤ N)
    (h : Occurs s k g N M) (T : ℕ) : Occurs s k g (N + T) M := by
  induction T with
  | zero => exact h
  | succ T ih => exact ih.succ hg hs hk (hN.trans (Nat.le_add_right N T))

end Pieces

section Blocks

variable {s k : ℕ}

/-- The individuals `0, …, n - 1` in a circle, each of whom names the `k < n` who follow him. -/
private def circulant (n k : ℕ) (hk : k < n) : Population (ZMod n) k where
  names i := (Finset.range k).image fun r : ℕ => i + (r + 1 : ℕ)
  notMem_names i := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and, add_eq_left]
    intro r hr h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd r.succ_pos h) (by omega)
  card_names i := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r hr r' hr' h
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel h)
    simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega

private lemma add_mem_within_circulant {n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : ZMod n) (t : ℕ) :
    ∀ r ≤ k + t, i + (r : ℕ) ∈ (circulant n k hkn).within (t + 1) i := by
  induction t with
  | zero =>
    intro r hr
    rcases r with _ | r
    · simpa using self_mem_within _ _ _
    · refine mem_within _ |>.2 ⟨1, le_rfl, ?_⟩
      rw [step_one]
      exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 (by omega), rfl⟩
  | succ t ih =>
    intro r hr
    rw [within_succ', Finset.mem_union, Finset.mem_biUnion]
    rcases Nat.lt_or_ge (k + t) r with h | h
    · refine .inr ⟨i + (t + 1 : ℕ), ih _ (by omega), ?_⟩
      refine Finset.mem_image.2 ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [add_assoc, ← Nat.cast_add]
      congr 2; omega
    · exact .inl (ih r h)

/-- A circle of `s + k` individuals, each of whom names the `k` who follow him, is a
relationship. -/
private lemma occurs_block (hs : 1 ≤ s) (hk : 1 ≤ k) : Occurs s k (s + k) (s + k) 1 := by
  have : NeZero (s + k) := ⟨by omega⟩
  have hkn : k < s + k := by omega
  have h := occurs_of_population (s := s) (g := s + k) (by omega) (circulant (s + k) k hkn)
  rw [ZMod.card] at h
  have hw : ∀ i, (circulant (s + k) k hkn).within s i = Finset.univ := by
    intro i
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    refine Finset.eq_univ_of_forall fun j => ?_
    have hj := add_mem_within_circulant hk hkn i t (j - i).val
      (by have := (j - i).val_lt; omega)
    simpa using hj
  convert h
  symm
  rw [numRelationships, Finset.card_eq_one]
  refine ⟨Finset.univ, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun A hA => ?_⟩⟩
  · exact mem_relationships.2 ⟨by simp, fun i _ => hw i⟩
  · obtain ⟨i, hi⟩ := nonempty_of_mem_relationships (by omega) hA
    rw [← (mem_relationships.1 hA).2 i hi, hw]

/-- A clique of `k + 1` individuals has no relationship of `s + k` persons when `s ≥ 2`. -/
private lemma occurs_clique (hs : 2 ≤ s) : Occurs s k (s + k) (k + 1) 0 := by
  refine ⟨⟨fun i => Finset.univ.erase i, by simp, by simp⟩, ?_⟩
  rw [numRelationships, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  have h1 := (mem_relationships.1 hA).1
  have h2 := A.card_le_univ
  rw [Fintype.card_fin] at h2
  omega

/-- When each of `k + 2` individuals leaves out a different one of the others, there is no clique
of `k + 1`. -/
private lemma occurs_cycle (hk : 1 ≤ k) : Occurs 1 k (1 + k) (k + 2) 0 := by
  have hne : ∀ i : Fin (k + 2), i + 1 ≠ i := by simp
  refine ⟨⟨fun i => (Finset.univ.erase i).erase (i + 1), by simp, fun i => ?_⟩, ?_⟩
  · rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp)]
    simp
  rw [numRelationships, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨h1, h2⟩ := mem_relationships.1 hA
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < #A by omega)
  have key : ∀ i ∈ A, i + 1 = j := by
    intro i hi
    by_contra hne
    refine hj (h2.names_subset le_rfl hi ?_)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hne h.symm, fun h => hj (h ▸ hi)⟩
  exact hab (add_right_cancel ((key a ha).trans (key b hb).symm))

end Blocks

/-- The numbers `T ≥ 1` for which no population has `T` individuals and no `s + k` person `s` step
`k` direction relationship: too few individuals to name `k` others, or, when `s = 1`, just enough
for the whole population to be a clique. -/
def Exceptional (s k T : ℕ) : Prop := (1 ≤ T ∧ T ≤ k) ∨ (s = 1 ∧ T = k + 1)

/-- Every pair `(M, T)` with `M ≥ 1`, and every pair `(0, T)` with `T` not exceptional, are the
number of relationships and the number of other individuals of a population. -/
theorem exists_population {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (M T : ℕ)
    (h : 1 ≤ M ∨ ¬ Exceptional s k T) :
    ∃ (N : ℕ) (P : Population (Fin N) k),
      P.numRelationships s (s + k) = M ∧ P.numOutside s (s + k) = T := by
  have hg : 1 ≤ s + k := by omega
  -- It suffices to give the number of relationships of a population of `(s + k) M + T` persons.
  suffices h : Occurs s k (s + k) ((s + k) * M + T) M by
    obtain ⟨P, hP⟩ := h
    refine ⟨_, P, hP, ?_⟩
    have := P.mul_numRelationships_add_numOutside s (s + k)
    rw [hP, Fintype.card_fin] at this
    omega
  rcases M with _ | M
  · rw [mul_zero, zero_add]
    rcases h with h | h
    · omega
    · simp only [Exceptional, not_or, not_and, not_le] at h
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · exact ⟨emptyPopulation _ _, numRelationships_of_isEmpty hg _⟩
      · have h1 := h.1 hT
        rcases Nat.lt_or_ge 1 s with h2 | h2
        · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ T by omega)
          exact (occurs_clique h2).add_right hg hs hk (by omega) T
        · obtain rfl : s = 1 := by omega
          have h3 := h.2 rfl
          obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (show k + 2 ≤ T by omega)
          exact (occurs_cycle hk).add_right hg hs hk (by omega) T
  · refine Occurs.add_right hg hs hk ?_ ?_ T
    · nlinarith
    · clear h
      induction M with
      | zero => simpa using occurs_block hs hk
      | succ M ih => simpa [mul_add] using ih.add hg (occurs_block hs hk)

/-- No population has an exceptional number of individuals and no relationship. -/
theorem not_exceptional {s k N : ℕ} (hs : 1 ≤ s) (P : Population (Fin N) k)
    (h : P.numRelationships s (s + k) = 0) : ¬ Exceptional s k (P.numOutside s (s + k)) := by
  have hN := P.mul_numRelationships_add_numOutside s (s + k)
  rw [h, mul_zero, zero_add, Fintype.card_fin] at hN
  rw [hN]
  -- When there is an individual, he and those whom he names are `k + 1`.
  have hlt : 1 ≤ N → k + 1 ≤ N := fun h1 => by
    have h2 := Finset.card_le_univ (insert (⟨0, h1⟩ : Fin N) (P.names ⟨0, h1⟩))
    rwa [Finset.card_insert_of_notMem (P.notMem_names _), P.card_names, Fintype.card_fin] at h2
  rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
  · have := hlt h1
    omega
  · -- When there are `k + 1` individuals, each of them names all the others.
    rw [numRelationships, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h
    refine h Finset.univ (mem_relationships.2 ⟨by simp [add_comm], fun i _ => ?_⟩)
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    have h3 : insert i (P.names i) ⊆ P.within 1 i :=
      Finset.insert_subset (P.self_mem_within 1 i)
        (P.step_one i ▸ P.step_subset_within le_rfl i)
    have h4 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem (P.notMem_names _), P.card_names] at h4
    exact (Fintype.card_fin (k + 1)).le.trans h4

end Goodman1961.Population
