module

public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7

open Finset

structure Wit where
  d : Fin 7 → ℕ
  A : Fin 7 → Finset (Fin 7)
  X : Fin 7 → Finset (Fin 14)
  B : Fin 14 → Finset (Fin 14)
  hd : ∀ i, 7 ≤ d i ∧ d i ≤ 10
  hAsymm : ∀ i j, j ∈ A i ↔ i ∈ A j
  hAirr : ∀ i, i ∉ A i
  hAcard : ∀ i, (A i).card = d i - 7
  hX : ∀ i, (X i).card = 6
  hcol : ∀ w, (univ.filter fun i => w ∈ X i).card = 3
  hBirr : ∀ w, w ∉ B w
  hBsymm : ∀ w v, v ∈ B w ↔ w ∈ B v
  hBcard : ∀ w, (B w).card = 7
  hST : ∀ i w, (A i ∩ univ.filter fun j => w ∈ X j).card + (X i ∩ B w).card ≤ if w ∈ X i then 3 else d i - 4
  hTT : ∀ w v, w ≠ v →
    ((univ.filter fun i => w ∈ X i) ∩ univ.filter fun i => v ∈ X i).card + (B w ∩ B v).card =
      if v ∈ B w then 3 else 6
  hSS : ∀ i j, i ≠ j → (X i ∩ X j).card + (A i ∩ A j).card + 1 ≤ if j ∈ A i then 3 else d i + d j - 14

namespace Wit

variable (W : Wit)

def col (w : Fin 14) : Finset (Fin 7) := univ.filter fun i => w ∈ W.X i

theorem mem_col (w : Fin 14) (i : Fin 7) : i ∈ W.col w ↔ w ∈ W.X i := by simp [col]

theorem row12 (i : Fin 7) : ∑ j : Fin 7, (if j = i then 0 else (W.X i ∩ W.X j).card) = 12 := by
  have h1 : ∑ j : Fin 7, (W.X i ∩ W.X j).card = ∑ w ∈ W.X i, (W.col w).card := by
    calc ∑ j : Fin 7, (W.X i ∩ W.X j).card = ∑ j : Fin 7, ∑ w ∈ W.X i, (if w ∈ W.X j then 1 else 0) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← Finset.card_filter, filter_mem_eq_inter]
      _ = ∑ w ∈ W.X i, ∑ j : Fin 7, (if w ∈ W.X j then 1 else 0) := sum_comm
      _ = ∑ w ∈ W.X i, (W.col w).card := by
          refine sum_congr rfl fun w _ => ?_
          rw [← Finset.card_filter]; rfl
  have h2 : ∑ w ∈ W.X i, (W.col w).card = 18 := by
    have hc : ∀ w, (W.col w).card = 3 := W.hcol
    rw [sum_congr rfl fun w _ => hc w, sum_const, W.hX i]; rfl
  have h3 : ∑ j : Fin 7, (if j = i then 0 else (W.X i ∩ W.X j).card) + (W.X i ∩ W.X i).card =
      ∑ j : Fin 7, (W.X i ∩ W.X j).card := by
    rw [← Fintype.sum_ite_eq' i (fun j => (W.X i ∩ W.X j).card), ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs with h <;> simp [h]
  rw [inter_self, W.hX i] at h3
  omega

end Wit

namespace Wit

def perm (W : Wit) (σ : Equiv.Perm (Fin 7)) : Wit where
  d := fun i => W.d (σ i)
  A := fun i => univ.filter fun j => σ j ∈ W.A (σ i)
  X := fun i => W.X (σ i)
  B := W.B
  hd := fun i => W.hd (σ i)
  hAsymm := fun i j => by simp only [mem_filter, mem_univ, true_and]; exact W.hAsymm _ _
  hAirr := fun i => by simp only [mem_filter, mem_univ, true_and]; exact W.hAirr _
  hAcard := fun i => by
    rw [← W.hAcard (σ i), ← card_map σ.toEmbedding]
    congr 1; ext j; simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨σ.symm j, by simpa using h, by simp⟩
  hX := fun i => W.hX (σ i)
  hcol := fun w => by
    rw [← W.hcol w, ← card_map σ.toEmbedding]
    congr 1; ext j; simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨σ.symm j, by simpa using h, by simp⟩
  hBirr := W.hBirr
  hBsymm := W.hBsymm
  hBcard := W.hBcard
  hST := fun i w => by
    have h := W.hST (σ i) w
    have e : (univ.filter fun j => σ j ∈ W.A (σ i)) ∩ (univ.filter fun j => w ∈ W.X (σ j)) =
        ((W.A (σ i) ∩ univ.filter fun j => w ∈ W.X j)).map σ.symm.toEmbedding := by
      ext j; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨σ j, ⟨h1, h2⟩, by simp⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; simpa using And.intro h1 h2
    rw [e, card_map]; exact h
  hTT := fun w v hwv => by
    have h := W.hTT w v hwv
    have e : ((univ.filter fun i => w ∈ W.X (σ i)) ∩ univ.filter fun i => v ∈ W.X (σ i)) =
        ((univ.filter fun i => w ∈ W.X i) ∩ univ.filter fun i => v ∈ W.X i).map σ.symm.toEmbedding := by
      ext j; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨σ j, ⟨h1, h2⟩, by simp⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; simpa using And.intro h1 h2
    rw [e, card_map]; exact h
  hSS := fun i j hij => by
    have h := W.hSS (σ i) (σ j) (fun h => hij (σ.injective h))
    have e : (univ.filter fun k => σ k ∈ W.A (σ i)) ∩ (univ.filter fun k => σ k ∈ W.A (σ j)) =
        (W.A (σ i) ∩ W.A (σ j)).map σ.symm.toEmbedding := by
      ext k; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨σ k, ⟨h1, h2⟩, by simp⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; simpa using And.intro h1 h2
    have hm : (j ∈ univ.filter fun k => σ k ∈ W.A (σ i)) ↔ σ j ∈ W.A (σ i) := by simp
    rw [e, card_map]
    by_cases hj : σ j ∈ W.A (σ i)
    · simp only [hm.2 hj, hj, ↓reduceIte] at h ⊢; exact h
    · have hj' : ¬ (j ∈ univ.filter fun k => σ k ∈ W.A (σ i)) := fun h' => hj (hm.1 h')
      simp only [hj', hj, ↓reduceIte] at h ⊢; exact h

theorem perm_X (W : Wit) (σ : Equiv.Perm (Fin 7)) (i : Fin 7) : (W.perm σ).X i = W.X (σ i) := rfl
theorem perm_d (W : Wit) (σ : Equiv.Perm (Fin 7)) (i : Fin 7) : (W.perm σ).d i = W.d (σ i) := rfl
theorem mem_perm_A (W : Wit) (σ : Equiv.Perm (Fin 7)) (i j : Fin 7) : j ∈ (W.perm σ).A i ↔ σ j ∈ W.A (σ i) := by
  simp [perm]

end Wit

end LeapsInBounds.Proofs.BookRamsey4722.No7
