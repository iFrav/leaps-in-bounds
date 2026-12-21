module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Pen

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset

structure Wit9 where
  q : Fin 9 → ℕ
  A : Fin 9 → Finset (Fin 9)
  X : Fin 9 → Finset (Fin 12)
  Y : Fin 12 → Finset (Fin 12)
  D : Fin 9 → Fin 9 → ℕ
  hq : ∑ i, q i = 3
  hAsymm : ∀ i j, j ∈ A i ↔ i ∈ A j
  hAirr : ∀ i, i ∉ A i
  hAcard : ∀ i, (A i).card + q i = 3
  hX : ∀ i, (X i).card = 5 + q i
  hcol : ∀ w, (univ.filter fun i => w ∈ X i).card = 4
  hYirr : ∀ w, w ∉ Y w
  hYsymm : ∀ w v, v ∈ Y w ↔ w ∈ Y v
  hYcard : ∀ w, (Y w).card = 5
  hDsymm : ∀ i j, D i j = D j i
  hDdiag : ∀ i, D i i = 0
  hDle : ∀ i, ∑ j, D i j + q i ≤ 3
  hSS : ∀ i j, i ≠ j → (X i ∩ X j).card + (A i ∩ A j).card + D i j + 1 = if j ∈ A i then 3 else 4
  hST : ∀ i w, (A i ∩ univ.filter fun j => w ∈ X j).card + (X i ∩ Y w).card ≤ if w ∈ X i then 3 else 4
  hTT : ∀ w v, w ≠ v →
    ((univ.filter fun i => w ∈ X i) ∩ univ.filter fun i => v ∈ X i).card + (Y w ∩ Y v).card ≤
      if v ∈ Y w then 3 else 4

namespace Wit9

variable (W : Wit9)

def col (w : Fin 12) : Finset (Fin 9) := univ.filter fun i => w ∈ W.X i

theorem mem_col (w : Fin 12) (i : Fin 9) : i ∈ W.col w ↔ w ∈ W.X i := by simp [col]

theorem sum_inter (i : Fin 9) : ∑ j, (W.X i ∩ W.X j).card = 4 * (W.X i).card := by
  have e : ∀ j, (W.X i ∩ W.X j).card = ∑ w ∈ W.X i, if w ∈ W.X j then 1 else 0 := by
    intro j; rw [← filter_mem_eq_inter, card_filter]
  simp only [e]
  rw [sum_comm]
  have : ∀ w ∈ W.X i, ∑ j, (if w ∈ W.X j then 1 else 0) = 4 := by
    intro w _; rw [← card_filter]; exact W.hcol w
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

def B (i j : Fin 9) : ℤ := (if j ∈ W.A i then 2 else 3) - ((W.A i ∩ W.A j).card : ℤ)

def delta (i : Fin 9) : ℤ := ∑ j, (if j = i then 0 else W.B i j) - 3 * (5 + (W.q i : ℤ))

theorem inter_eq (i j : Fin 9) (hij : i ≠ j) : ((W.X i ∩ W.X j).card : ℤ) = W.B i j - W.D i j := by
  have h := W.hSS i j hij
  simp only [B]
  split_ifs at h ⊢ <;> omega

theorem row_D (i : Fin 9) : ∑ j, (W.D i j : ℤ) = W.delta i := by
  have pt : ∀ j, (W.D i j : ℤ) = (if j = i then 0 else W.B i j) -
      (if j = i then 0 else ((W.X i ∩ W.X j).card : ℤ)) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [W.hDdiag]
    · simp only [hj, ite_false]
      have := W.inter_eq i j (Ne.symm hj)
      linarith
  have s1 : ∑ j, (if j = i then (0 : ℤ) else ((W.X i ∩ W.X j).card : ℤ)) = 3 * (5 + (W.q i : ℤ)) := by
    have e : ∀ j, (if j = i then (0 : ℤ) else ((W.X i ∩ W.X j).card : ℤ)) =
        ((W.X i ∩ W.X j).card : ℤ) - (if j = i then ((W.X i ∩ W.X j).card : ℤ) else 0) := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ite_true, inter_self]
    have h4 : ((∑ j, (W.X i ∩ W.X j).card : ℕ) : ℤ) = 4 * (W.X i).card := by
      rw [W.sum_inter i]; push_cast; ring
    push_cast at h4
    rw [h4, W.hX i]; push_cast; ring
  rw [sum_congr rfl fun j _ => pt j, sum_sub_distrib, s1]
  rfl

theorem delta_nonneg (i : Fin 9) : 0 ≤ W.delta i := by
  rw [← W.row_D i]; positivity

theorem delta_le (i : Fin 9) : W.delta i + W.q i ≤ 3 := by
  rw [← W.row_D i]
  have := W.hDle i
  exact_mod_cast this

theorem inter_A_le (i j : Fin 9) (hj : j ∈ W.A i) : (W.A i ∩ W.A j).card ≤ 2 := by
  have hij : i ≠ j := fun e => W.hAirr i (e ▸ hj)
  have h := W.hSS i j hij
  rw [ite_eq_left hj] at h
  omega

theorem B_nonneg (i j : Fin 9) (hij : i ≠ j) : 0 ≤ W.B i j := by
  have := W.inter_eq i j hij
  have : (0 : ℤ) ≤ (W.X i ∩ W.X j).card := by positivity
  have : (0 : ℤ) ≤ W.D i j := by positivity
  linarith

end Wit9

end LeapsInBounds.Proofs.BookRamsey4722.No9
