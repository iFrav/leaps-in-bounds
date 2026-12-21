module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsInv
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsStepWin

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def Good (LO HI : Nat) (u : Nat → Bool) (X : Nat → Nat) (j y : Nat) : Prop :=
  ∀ i < 10, u i = false → tab4 LO i j ≤ cnt11 (X i &&& y) ∧ cnt11 (X i &&& y) ≤ tab4 HI i j

def DpOK (LO HI : Nat) (c : Nat → Nat) (u : Nat → Bool) (X : Nat → Nat) (Dp : Nat) : Prop :=
  (∀ p, Dp.testBit p = true → p < 20490 ∧ p % 2049 < 2048 ∧ u (p / 2049) = true) ∧
  ∀ j < 10, u j = true → ∀ y < 2048, cnt11 y = c j → Good LO HI u X j y → Dp.testBit (2049 * j + y) = true

theorem winR_out {d : Dat} {r x L' Dp p : Nat} (hL : L'.testBit p = false) : (winR d r x L' Dp).testBit p = false := by
  unfold winR
  rw [Nat.testBit_and, Nat.testBit_and, testBit_geP_out _ _ _ _ _ _ _ hL (by simp [Nat.testBit_and, hL])
    (by simp [Nat.testBit_and, hL]) (by simp [Nat.testBit_and, hL]) (by simp [Nat.testBit_and, hL])]
  simp

theorem winR_sub {d : Dat} {r x L' Dp p : Nat} (h : (winR d r x L' Dp).testBit p = true) : Dp.testBit p = true := by
  unfold winR at h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1.1

theorem DpOK_step {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {c : Nat → Nat} {u : Nat → Bool} {X : Nat → Nat} {L Dp r x : Nat}
    (hL : LOK u L) (hD : DpOK LO HI c u X Dp) (hr : r < 10) (hu : u r = true)
    (hhi : ∀ j < 10, j ≠ r → tab4 HI r j < 15) :
    DpOK LO HI c (uAfter u r) (xAfter X r x)
      (winR (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) r x (L ^^^ (cU <<< (2049 * r))) Dp) := by
  have hL' := LOK_step hL hr hu
  constructor
  · intro p hp
    have hsub := hD.1 p (winR_sub hp)
    cases hl : (L ^^^ (cU <<< (2049 * r))).testBit p
    · rw [winR_out hl] at hp; exact absurd hp (by simp)
    · rw [hL'] at hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      exact ⟨hsub.1, hsub.2.1, hl.2⟩
  · intro j hj huj y hy hc hg
    simp only [uAfter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at huj
    have hjr : j ≠ r := huj.2
    have hl : (L ^^^ (cU <<< (2049 * r))).testBit (2049 * j + y) = true := by
      rw [hL']
      have e1 : (2049 * j + y) / 2049 = j := by omega
      have e2 : (2049 * j + y) % 2049 = y := by omega
      simp only [e1, e2, uAfter, huj.1]
      simp [hy]; omega
    rw [winR_testBit x _ Dp hr hj hjr hy hl (hhi j hj hjr)]
    have hold : Dp.testBit (2049 * j + y) = true := by
      apply hD.2 j hj huj.1 y hy hc
      intro i hi hui
      have hir : i ≠ r := by rintro rfl; rw [hu] at hui; exact absurd hui (by simp)
      have h1 : uAfter u r i = false := by simp [uAfter, hui]
      have := hg i hi h1
      simp only [xAfter, hir, ite_false] at this
      exact this
    have hrr : uAfter u r r = false := by simp [uAfter]
    have hw := hg r hr hrr
    simp only [xAfter, ite_true] at hw
    simp [hold, hw]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
