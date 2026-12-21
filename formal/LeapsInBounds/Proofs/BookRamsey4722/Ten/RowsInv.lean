module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsLow
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsBlk

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def uAfter (u : Nat → Bool) (r : Nat) : Nat → Bool := fun j => u j && !(j == r)

def xAfter (X : Nat → Nat) (r x : Nat) : Nat → Nat := fun i => if i = r then x else X i

def LOK (u : Nat → Bool) (L : Nat) : Prop :=
  ∀ p, L.testBit p = (decide (p < 20490 ∧ p % 2049 < 2048) && u (p / 2049))

def GOK (u : Nat → Bool) (G : Nat) : Prop :=
  ∀ p, G.testBit p = (decide (p < 20490 ∧ p % 2049 = 2048) && u (p / 2049))

def PmOK (u : Nat → Bool) (Pm : Nat) : Prop := ∀ i, Pm.testBit i = (decide (i < 10) && !u i)

def XPOK (u : Nat → Bool) (X : Nat → Nat) (XP : Nat) : Prop :=
  ∀ p, XP.testBit p = (decide (p < 110) && !u (p / 11) && (X (p / 11)).testBit (p % 11))

theorem LOK_step {u : Nat → Bool} {L r : Nat} (hL : LOK u L) (hr : r < 10) (hu : u r = true) :
    LOK (uAfter u r) (L ^^^ (cU <<< (2049 * r))) := by
  intro p
  rw [Nat.testBit_xor, hL, testBit_shiftLeft_cU]
  simp only [uAfter]
  by_cases hb : 2049 * r ≤ p ∧ p < 2049 * r + 2048
  · have e1 : p / 2049 = r := by omega
    have e2 : p % 2049 < 2048 := by omega
    have e3 : p < 20490 := by omega
    simp [hb, e1, e2, e3, hu]
  · by_cases hpr : p / 2049 = r
    · have e2 : ¬ p % 2049 < 2048 := by omega
      simp [hb, hpr, e2]
    · have : (p / 2049 == r) = false := by simp [hpr]
      simp [hb, this]

theorem GOK_step {u : Nat → Bool} {G r : Nat} (hG : GOK u G) (hr : r < 10) (hu : u r = true) :
    GOK (uAfter u r) (G ^^^ (1 <<< (2049 * r + 2048))) := by
  intro p
  rw [Nat.testBit_xor, hG, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [uAfter]
  by_cases hb : 2049 * r + 2048 = p
  · have e1 : p / 2049 = r := by omega
    have e2 : p % 2049 = 2048 := by omega
    have e3 : p < 20490 := by omega
    simp [hb, e1, e2, e3, hu]
  · by_cases hpr : p / 2049 = r
    · have e2 : ¬ p % 2049 = 2048 := by omega
      simp [hb, hpr, e2]
    · have : (p / 2049 == r) = false := by simp [hpr]
      simp [hb, this]

theorem PmOK_step {u : Nat → Bool} {Pm r : Nat} (hP : PmOK u Pm) (hr : r < 10) :
    PmOK (uAfter u r) (Pm ||| (1 <<< r)) := by
  intro i
  rw [Nat.testBit_or, hP, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [uAfter]
  by_cases h : r = i
  · subst h; simp [hr]
  · have : (i == r) = false := by simp; omega
    simp [h, this]

theorem XPOK_step {u : Nat → Bool} {X : Nat → Nat} {XP r x : Nat} (hXP : XPOK u X XP) (hr : r < 10)
    (hu : u r = true) (hx : x < 2048) :
    XPOK (uAfter u r) (xAfter X r x) (XP ||| (x <<< (11 * r))) := by
  intro p
  rw [Nat.testBit_or, hXP, Nat.testBit_shiftLeft]
  simp only [uAfter, xAfter]
  by_cases hpr : p / 11 = r
  · have e1 : 11 * r ≤ p := by omega
    have e2 : p - 11 * r = p % 11 := by omega
    have e3 : p < 110 := by omega
    simp [hpr, hu, e1, e2, e3]
  · have : (p / 11 == r) = false := by simp [hpr]
    simp only [this, hpr, ite_false, Bool.not_false, Bool.and_true]
    cases h1 : (decide (p < 110) && !u (p / 11) && (X (p / 11)).testBit (p % 11))
    · simp only [Bool.false_or]
      by_cases hle : 11 * r ≤ p
      · have : 11 ≤ p - 11 * r := by omega
        have hx' : x.testBit (p - 11 * r) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
            (le_trans (by norm_num : (2048 : Nat) ≤ 2 ^ 11) (Nat.pow_le_pow_right (by norm_num) this)))
        simp [hx']
      · simp [hle]
    · simp []

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
