module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Counting in finite sets

Numbers of elements with a property, sums over the subsets of a finite type by their traces on a set
and on its complement, a quotient of binomial coefficients, and a count of residues.
-/

@[expose] public section

open scoped Finset Nat

/-- If two properties agree outside `D`, the numbers of elements that have them differ by at most
the number of elements of `D`. -/
lemma abs_card_filter_sub_le {V : Type*} [Fintype V] [DecidableEq V] {A B : V → Prop}
    [DecidablePred A] [DecidablePred B] {D : Finset V} (h : ∀ i ∉ D, (A i ↔ B i)) :
    |(#(Finset.univ.filter A) : ℝ) - #(Finset.univ.filter B)| ≤ #D := by
  have key : ∀ (A B : V → Prop) [DecidablePred A] [DecidablePred B], (∀ i ∉ D, (A i ↔ B i)) →
      (#(Finset.univ.filter A) : ℝ) ≤ #(Finset.univ.filter B) + #D := by
    intro A B _ _ h
    have h1 : Finset.univ.filter A ⊆ Finset.univ.filter B ∪ D := fun i hi => by
      by_cases hD : i ∈ D
      · exact Finset.mem_union_right _ hD
      · simpa [hD, ← h i hD] using hi
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [abs_le]
  constructor
  · linarith [key B A fun i hi => (h i hi).symm]
  · linarith [key A B h]

/-- Two families of sets, in each of which an element belongs to at most one set, have the same
number of sets with `d ≥ 1` or more individuals in `S` if their traces of `d` or more elements on
`S` are the same. -/
lemma card_filter_trace_eq {V : Type*} [Finite V] {S : Set V} {F F' : Finset (Finset V)} {d : ℕ}
    (hd : 1 ≤ d)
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

/-- A sum over all the subsets of a finite type, by the traces on `F` and on its complement. -/
lemma sum_eq_sum_powerset {V : Type*} [Fintype V] [DecidableEq V] (F : Finset V)
    (h : Finset V → Finset V → ℝ) :
    ∑ s : Finset V, h (s ∩ F) (s \ F) = ∑ B ∈ F.powerset, ∑ C ∈ Fᶜ.powerset, h B C := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun s => (s ∩ F, s \ F)) (fun x => x.1 ∪ x.2) (fun s _ => ?_)
    (fun _ _ => Finset.mem_univ _) (fun s _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, fun i hi => by simpa using (Finset.mem_sdiff.1 hi).2⟩
  · ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : ∀ i ∈ x.1, i ∈ F := fun i hi => hx.1 hi
    have h2 : ∀ i ∈ x.2, i ∉ F := fun i hi => by simpa using hx.2 hi
    refine Prod.ext ?_ ?_
    · ext i; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.1.resolve_right fun h' => h2 i h' h.2, fun h => ⟨.inl h, h1 i h⟩⟩
    · ext i; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.1.resolve_left fun h' => h.2 (h1 i h'), fun h => ⟨.inr h, h2 i h⟩⟩

/-- `C(n - i, k) / C(n, k) = (n - k) ^ [i] / n ^ [i]`. -/
lemma choose_div_choose {n k i : ℕ} (h : k + i ≤ n) :
    ((n - i).choose k : ℝ) / n.choose k = ((n - k).descFactorial i : ℝ) / n.descFactorial i := by
  have h1 := Nat.choose_mul (n := n) (Nat.le_add_right i k)
  have h2 := Nat.choose_mul (n := n) (Nat.le_add_left k i)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add, h1] at h2
  have h3 : ((n.choose k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h4 : ((n.descFactorial i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  rw [div_eq_div_iff h3 h4, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  have h5 : (n.choose i : ℝ) * (n - i).choose k = n.choose k * (n - k).choose i := by
    exact_mod_cast h2
  push_cast
  linear_combination (i ! : ℝ) * h5

/-- For `q ≤ m`, each residue `x` modulo `m` is of the form `q y + r` with `0 ≤ r < q` for exactly
`q` residues `y`: the quotients by `q` of the numbers `x, x + m, …, x + (q - 1) m`. -/
lemma card_filter_mul_add_eq {m q : ℕ} [NeZero m] (hq : q ≤ m) (x : ZMod m) :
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
