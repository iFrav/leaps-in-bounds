module

public import LeapsInBounds.Proofs.BookRamsey4722.No9H
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset

namespace Wit9

variable (W : Wit9)

theorem filter_pre (τ : Equiv.Perm (Fin 12)) (w : Fin 12) :
    (univ.filter fun i : Fin 9 => w ∈ pre τ (W.X i)) = univ.filter fun i => τ w ∈ W.X i := by
  ext j; simp [mem_pre]

def relabelT (τ : Equiv.Perm (Fin 12)) : Wit9 where
  q := W.q
  A := W.A
  X i := pre τ (W.X i)
  Y w := pre τ (W.Y (τ w))
  D := W.D
  hq := W.hq
  hAsymm := W.hAsymm
  hAirr := W.hAirr
  hAcard := W.hAcard
  hX i := by rw [card_pre]; exact W.hX i
  hcol w := by rw [filter_pre]; exact W.hcol (τ w)
  hYirr w := by rw [mem_pre]; exact W.hYirr _
  hYsymm w v := by rw [mem_pre, mem_pre]; exact W.hYsymm _ _
  hYcard w := by rw [card_pre]; exact W.hYcard _
  hDsymm := W.hDsymm
  hDdiag := W.hDdiag
  hDle := W.hDle
  hSS i j hij := by rw [← pre_inter, card_pre]; exact W.hSS i j hij
  hST i w := by
    rw [filter_pre, ← pre_inter, card_pre]
    simp only [mem_pre]
    exact W.hST i (τ w)
  hTT w v hwv := by
    rw [filter_pre, filter_pre, ← pre_inter, card_pre]
    simp only [mem_pre]
    exact W.hTT (τ w) (τ v) (τ.injective.ne hwv)

end Wit9

def cd (s : Finset (Fin 9)) : ℕ := ∑ r ∈ s, 2 ^ (8 - (r : ℕ))

theorem geom_tail (i : Fin 9) : ∑ r ∈ univ.filter (fun r : Fin 9 => i < r), 2 ^ (8 - (r : ℕ)) + 1 = 2 ^ (8 - (i : ℕ)) := by
  fin_cases i <;> decide

theorem cd_mono {s s' : Finset (Fin 9)} {i : Fin 9} (hc : cd s' ≤ cd s) (hag : ∀ r : Fin 9, r < i → (r ∈ s ↔ r ∈ s'))
    (hi : i ∈ s') : i ∈ s := by
  by_contra hns
  have e1 := sum_filter_add_sum_filter_not s (fun r : Fin 9 => r < i) fun r => 2 ^ (8 - (r : ℕ))
  have e2 := sum_filter_add_sum_filter_not s' (fun r : Fin 9 => r < i) fun r => 2 ^ (8 - (r : ℕ))
  have hlo : s.filter (fun r => r < i) = s'.filter (fun r => r < i) := by
    ext r; simp only [mem_filter]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hag r h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hag r h2).2 h1, h2⟩
  have hup : ∑ r ∈ s.filter (fun r => ¬ r < i), 2 ^ (8 - (r : ℕ)) ≤
      ∑ r ∈ univ.filter (fun r : Fin 9 => i < r), 2 ^ (8 - (r : ℕ)) := by
    apply sum_le_sum_of_subset
    intro r hr
    simp only [mem_filter, mem_univ, true_and, not_lt] at hr ⊢
    rcases hr.2.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hr.1) hns
  have hlow : 2 ^ (8 - (i : ℕ)) ≤ ∑ r ∈ s'.filter (fun r => ¬ r < i), 2 ^ (8 - (r : ℕ)) :=
    single_le_sum (f := fun r : Fin 9 => 2 ^ (8 - (r : ℕ))) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨hi, lt_irrefl i⟩)
  have hg := geom_tail i
  simp only [cd] at hc
  rw [hlo] at e1
  omega

namespace Wit9

variable (W : Wit9)

def colc (w : Fin 12) : ℕ := cd (W.col w)

theorem colc_relabelT (τ : Equiv.Perm (Fin 12)) (w : Fin 12) : (W.relabelT τ).colc w = W.colc (τ w) := by
  show cd (univ.filter fun i => w ∈ pre τ (W.X i)) = cd (univ.filter fun i => τ w ∈ W.X i)
  rw [filter_pre]

theorem exists_colsorted : ∃ W' : Wit9, W'.q = W.q ∧ W'.A = W.A ∧ W'.D = W.D ∧
    ∀ (i : Fin 9) (w w' : Fin 12), (w' : ℕ) = w + 1 → (∀ r : Fin 9, r < i → (w ∈ W'.X r ↔ w' ∈ W'.X r)) →
      w' ∈ W'.X i → w ∈ W'.X i := by
  refine ⟨W.relabelT (Tuple.sortDesc W.colc), rfl, rfl, rfl, ?_⟩
  set τ := Tuple.sortDesc W.colc
  intro i w w' hw hag hi
  have hanti : Antitone (W.colc ∘ τ) := Tuple.antitone_sortDesc W.colc
  have hle : w ≤ w' := Fin.le_def.2 (by omega)
  have hc : (W.relabelT τ).colc w' ≤ (W.relabelT τ).colc w := by
    rw [colc_relabelT, colc_relabelT]; exact hanti hle
  have h := cd_mono (s := (W.relabelT τ).col w) (s' := (W.relabelT τ).col w') (i := i) hc
    (fun r hr => by rw [mem_col, mem_col]; exact hag r hr) ((mem_col _ _ _).2 hi)
  exact (mem_col _ _ _).1 h

end Wit9

end LeapsInBounds.Proofs.BookRamsey4722.No9
