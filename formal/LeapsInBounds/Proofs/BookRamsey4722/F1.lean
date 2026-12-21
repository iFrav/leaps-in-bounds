module

public import LeapsInBounds.Proofs.BookRamsey4722.S1
public import LeapsInBounds.Proofs.BookRamsey4722.F2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def crossInter (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u i j : Fin 22) : ℤ :=
  ∑ w, ab G u w * (ar G i w * ar G j w)

def commonS (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u i j : Fin 22) : ℤ :=
  ∑ w, ar G u w * (ar G i w * ar G j w)

theorem cRR_split (u i j : Fin 22) (hi : G.Adj u i) (hj : G.Adj u j) :
    cRR G i j = 1 + commonS G u i j + crossInter G u i j := by
  have h := sum_split (G := G) u (fun w => ar G i w * ar G j w)
  have hu : ar G i u * ar G j u = 1 := by
    simp [ar, G.adj_comm i u, G.adj_comm j u, hi, hj]
  rw [hu] at h
  simp only [cRR, commonS, crossInter]
  linarith

theorem cross_le (hG : Valid G) (u i j : Fin 22) (hi : G.Adj u i) (hj : G.Adj u j) (ne : i ≠ j) :
    crossInter G u i j ≤ (if G.Adj i j then 3 else degR G i + degR G j - 14) - 1 - commonS G u i j := by
  have hs := cRR_split u i j hi hj
  split_ifs with h
  · have := codeg_red hG ne h; linarith
  · have := codeg_blue hG ne h; linarith

section Mono

variable {α : Type*} [Fintype α] [DecidableEq α]

def bH (H : α → α → Prop) [DecidableRel H] (d : α → ℤ) (i j : α) : ℤ :=
  (if H i j then 3 else d i + d j - 14) - 1 - ∑ v, (if H i v ∧ H j v then 1 else 0)

theorem bH_le_bbar (P : Finset α) (F H : α → α → Prop) [DecidableRel F] [DecidableRel H] (d : α → ℤ)
    (hFH : ∀ i j, F i j → H i j) (hdec : ∀ i j, (i ∈ P ∨ j ∈ P) → H i j → F i j) (i j : α) :
    bH H d i j ≤ bbar P F d i j := by
  have hc : ∑ v, (if F i v ∧ F j v then (1 : ℤ) else 0) ≤ ∑ v, (if H i v ∧ H j v then 1 else 0) :=
    sum_le_sum fun v _ => by
      by_cases h : F i v ∧ F j v
      · simp [h, hFH i v h.1, hFH j v h.2]
      · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have hcap : (if H i j then 3 else d i + d j - 14) ≤
      (if i ∈ P ∨ j ∈ P then (if F i j then 3 else d i + d j - 14) else max 3 (d i + d j - 14)) := by
    by_cases hd : i ∈ P ∨ j ∈ P
    · have : H i j ↔ F i j := ⟨hdec i j hd, hFH i j⟩
      simp only [hd, ↓reduceIte, this, le_refl]
    · simp only [hd, ↓reduceIte]
      split_ifs <;> simp
  unfold bH bbar
  linarith

end Mono

end LeapsInBounds.Proofs.BookRamsey4722
