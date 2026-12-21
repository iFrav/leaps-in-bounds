module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem shiftRight_eq' (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

theorem bit_eq (x i : Nat) : bit x i = x.testBit i := by
  unfold bit
  rw [shiftRight_eq', land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> rw [h] <;> decide

def pv (q : Pl) (b : Nat) : Nat :=
  (q.c0.testBit b).toNat + 2 * (q.c1.testBit b).toNat + 4 * (q.c2.testBit b).toNat + 8 * (q.c3.testBit b).toNat

theorem pv_lt (q : Pl) (b : Nat) : pv q b < 16 := by
  unfold pv
  cases q.c0.testBit b <;> cases q.c1.testBit b <;> cases q.c2.testBit b <;> cases q.c3.testBit b <;> decide

theorem pv_zero (b : Nat) : pv ⟨0, 0, 0, 0⟩ b = 0 := by simp [pv]

theorem pv_addPl (q : Pl) (P b : Nat) : pv (addPl q P) b = (pv q b + (P.testBit b).toNat) % 16 := by
  simp only [pv, addPl, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_land]
  cases q.c0.testBit b <;> cases q.c1.testBit b <;> cases q.c2.testBit b <;> cases q.c3.testBit b <;>
    cases P.testBit b <;> decide

def cntN : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | P :: Ps, x, b => (if x.testBit 0 && P.testBit b then 1 else 0) + cntN Ps (x >>> 1) b

theorem pv_cntL (Ps : List Nat) (x : Nat) (q : Pl) (b : Nat) :
    pv (cntL Ps x q) b = (pv q b + cntN Ps x b) % 16 := by
  induction Ps generalizing x q with
  | nil => simp [cntL, cntN, Nat.mod_eq_of_lt (pv_lt q b)]
  | cons P Ps ih =>
    simp only [cntL, cntN, ih, bit_eq, shiftRight_eq']
    cases hx : x.testBit 0
    · simp
    · simp only [Bool.cond_true, pv_addPl, Bool.true_and]
      cases hP : P.testBit b <;> simp; omega

theorem pv_cntL_zero (Ps : List Nat) (x b : Nat) (h : cntN Ps x b < 16) :
    pv (cntL Ps x ⟨0, 0, 0, 0⟩) b = cntN Ps x b := by
  rw [pv_cntL, pv_zero, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem testBit_ge (U : Nat) (q : Pl) (k b : Nat) (hU : U.testBit b = true) :
    (ge U q k).testBit b = decide (k ≤ pv q b) := by
  by_cases hk : 16 ≤ k
  · have hb : Nat.ble 16 k = true := Nat.ble_eq.mpr hk
    have := pv_lt q b
    simp only [ge, hb, Bool.cond_true, Nat.zero_testBit]
    symm; simp only [decide_eq_false_iff_not, not_le]; omega
  · have hk' : k < 16 := by omega
    have hb : Nat.ble 16 k = false := by
      rcases h : Nat.ble 16 k
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) hk
    have hkd : k = (k.testBit 0).toNat + 2 * (k.testBit 1).toNat + 4 * (k.testBit 2).toNat +
        8 * (k.testBit 3).toNat := by
      interval_cases k <;> rfl
    simp only [ge, hb, Bool.cond_false, bit_eq]
    unfold pv
    generalize k.testBit 0 = a0 at hkd ⊢
    generalize k.testBit 1 = a1 at hkd ⊢
    generalize k.testBit 2 = a2 at hkd ⊢
    generalize k.testBit 3 = a3 at hkd ⊢
    subst hkd
    simp only [land_eq, lor_eq]
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    · simp only [Bool.cond_true, Bool.cond_false, Nat.testBit_land, Nat.testBit_lor]
      cases q.c0.testBit b <;> cases q.c1.testBit b <;> cases q.c2.testBit b <;> cases q.c3.testBit b <;>
        simp [hU]

theorem testBit_rng (U : Nat) (q : Pl) (lo hi b : Nat) (hU : U.testBit b = true) :
    (rng U q lo hi).testBit b = decide (lo ≤ pv q b ∧ pv q b ≤ hi) := by
  simp only [rng, land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, testBit_ge U q _ b hU, hU]
  by_cases h1 : lo ≤ pv q b <;> by_cases h2 : pv q b ≤ hi <;> simp [h1, h2] <;> omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
