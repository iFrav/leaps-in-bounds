module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Bits
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B

open Finset

theorem tb_eq (x i : Nat) : tb x i = x.testBit i := by
  have h : Nat.land (Nat.shiftRight x i) 1 = (x >>> i) % 2 := Nat.and_one_is_mod _
  rw [tb, h, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with e | e <;> rw [e] <;> rfl

theorem land_bit (a b y : Nat) : (Nat.land a b).testBit y = (a.testBit y && b.testBit y) := Nat.testBit_and a b y
theorem lor_bit (a b y : Nat) : (Nat.lor a b).testBit y = (a.testBit y || b.testBit y) := Nat.testBit_or a b y
theorem xor_bit (a b y : Nat) : (Nat.xor a b).testBit y = (a.testBit y ^^ b.testBit y) := Nat.testBit_xor a b y

theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h
theorem ble_f {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.2 fun e => h (Nat.le_of_ble_eq_true e)

theorem sl (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  show 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem pset_succ (n w : Nat) :
    pset (n + 1) w = 2 ^ 2 ^ n * cond (Nat.beq w n) (2 ^ 2 ^ n - 1) (pset n w) + pset n w := by
  rw [pset]; simp only [sl]; rfl

theorem pset_lt : ∀ n w, pset n w < 2 ^ 2 ^ n
  | 0, _ => by simp [pset]
  | n + 1, w => by
    have ih := pset_lt n w
    have hB : cond (Nat.beq w n) (2 ^ 2 ^ n - 1) (pset n w) ≤ 2 ^ 2 ^ n - 1 := by
      cases Nat.beq w n
      · exact Nat.le_sub_one_of_lt ih
      · exact le_rfl
    rw [pset_succ]
    have e : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [pow_succ, pow_mul, sq]
    rw [e]
    have h0 := Nat.mul_le_mul_left (2 ^ 2 ^ n) hB
    have h1 : 2 ^ 2 ^ n * (2 ^ 2 ^ n - 1) + 2 ^ 2 ^ n = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by
      have : 1 ≤ 2 ^ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.mul_sub, Nat.mul_one]
      have : 2 ^ 2 ^ n ≤ 2 ^ 2 ^ n * 2 ^ 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h3 := Nat.add_lt_add_of_le_of_lt h0 ih
    rw [h1] at h3
    exact h3

theorem testBit_high {n y : Nat} (h1 : 2 ^ n ≤ y) (h2 : y < 2 ^ (n + 1)) : y.testBit n = true := by
  have e : y = 2 ^ n + (y - 2 ^ n) := by omega
  have hl : y - 2 ^ n < 2 ^ n := by rw [pow_succ] at h2; omega
  rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]; rfl

theorem pset_bit : ∀ n w y, (pset n w).testBit y = (decide (y < 2 ^ n) && decide (w < n) && y.testBit w)
  | 0, w, y => by simp [pset]
  | n + 1, w, y => by
    have ih := pset_bit n w
    rw [pset_succ]
    rw [Nat.testBit_two_pow_mul_add _ (pset_lt n w)]
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    by_cases hy : y < 2 ^ n
    · rw [ite_eq_left hy, ih]
      by_cases hw : w = n
      · subst hw
        simp [Nat.testBit_lt_two_pow hy]
      · by_cases hw' : w < n
        · simp [hy, hw', show y < 2 ^ (n + 1) by omega, show w < n + 1 by omega]
        · simp [hw', show ¬ w < n + 1 by omega]
    · rw [ite_eq_right hy]
      by_cases hw : w = n
      · subst hw
        have hb : Nat.beq w w = true := Nat.beq_refl w
        rw [hb, Bool.cond_true, Nat.testBit_two_pow_sub_one]
        by_cases hy2 : y < 2 ^ (w + 1)
        · simp [hy2, testBit_high (by omega) hy2]; omega
        · simp [hy2]; omega
      · have hb : Nat.beq w n = false := Bool.eq_false_iff.2 fun e => hw (Nat.eq_of_beq_eq_true e)
        rw [hb, Bool.cond_false, ih]
        by_cases hw' : w < n
        · have e : y = 2 ^ n + (y - 2 ^ n) := by omega
          have hb2 : y.testBit w = (y - 2 ^ n).testBit w := by
            conv_lhs => rw [e]
            exact Nat.testBit_two_pow_add_gt hw' _
          rw [hb2]
          by_cases hy2 : y < 2 ^ (n + 1)
          · simp [hy2, hw', show y - 2 ^ n < 2 ^ n by omega, show w < n + 1 by omega]
          · simp [hy2, show ¬ y - 2 ^ n < 2 ^ n by omega]
        · simp [hw', show ¬ w < n + 1 by omega]

def val (q : Pl) (y : Nat) : Nat :=
  (q.c0.testBit y).toNat + 2 * (q.c1.testBit y).toNat + 4 * (q.c2.testBit y).toNat + 8 * (q.c3.testBit y).toNat

theorem val_lt (q : Pl) (y : Nat) : val q y < 16 := by
  unfold val
  cases q.c0.testBit y <;> cases q.c1.testBit y <;> cases q.c2.testBit y <;> cases q.c3.testBit y <;> decide

theorem addPl_val (q : Pl) (p y : Nat) (h : val q y + (p.testBit y).toNat < 16) :
    val (addPl q p) y = val q y + (p.testBit y).toNat := by
  unfold val at h ⊢
  simp only [addPl]
  show ((q.c0 ^^^ p).testBit y).toNat + 2 * ((q.c1 ^^^ (q.c0 &&& p)).testBit y).toNat +
    4 * ((q.c2 ^^^ (q.c1 &&& (q.c0 &&& p))).testBit y).toNat +
    8 * ((q.c3 ^^^ (q.c2 &&& (q.c1 &&& (q.c0 &&& p)))).testBit y).toNat = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  revert h
  cases q.c0.testBit y <;> cases q.c1.testBit y <;> cases q.c2.testBit y <;> cases q.c3.testBit y <;>
    cases p.testBit y <;> decide

def cntN : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | p :: ps, x, y => (x.testBit 0 && p.testBit y).toNat + cntN ps (Nat.shiftRight x 1) y

theorem cntL_val : ∀ (ps : List Nat) (x : Nat) (q : Pl) (y : Nat), val q y + cntN ps x y < 16 →
    val (cntL ps x q) y = val q y + cntN ps x y
  | [], _, _, _, _ => by simp [cntL, cntN]
  | p :: ps, x, q, y, h => by
    simp only [cntL, cntN] at h ⊢
    rw [tb_eq]
    cases hx : x.testBit 0
    · simp only [hx, Bool.cond_false, Bool.false_and, Bool.toNat_false, zero_add] at h ⊢
      exact cntL_val ps (Nat.shiftRight x 1) q y h
    · simp only [hx, Bool.cond_true, Bool.true_and] at h ⊢
      have ha := addPl_val q p y (by omega)
      rw [cntL_val ps (Nat.shiftRight x 1) (addPl q p) y (by rw [ha]; omega), ha]
      omega

theorem cntN_sum : ∀ (ps : List Nat) (x y : Nat),
    cntN ps x y = ∑ k ∈ range ps.length, (x.testBit k && (ps.getD k 0).testBit y).toNat
  | [], _, _ => by simp [cntN]
  | p :: ps, x, y => by
    rw [cntN, cntN_sum ps, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    show ((x >>> 1).testBit k && _).toNat = _
    rw [Nat.testBit_shiftRight, add_comm]

variable {U : Nat} (hU : ∀ y < 4096, U.testBit y = true)
include hU

omit hU in
theorem bits16 {k : Nat} (hk : k < 16) : k = (k.testBit 0).toNat + 2 * (k.testBit 1).toNat +
    4 * (k.testBit 2).toNat + 8 * (k.testBit 3).toNat := by
  interval_cases k <;> rfl

theorem geS_bit (q : Pl) (k : Nat) {y : Nat} (hy : y < 4096) :
    (geS U q k).testBit y = decide (k ≤ val q y) := by
  have hv := val_lt q y
  by_cases hk : 16 ≤ k
  · simp only [geS, ble_t hk, Bool.cond_true, Nat.zero_testBit]
    simp; omega
  · have hu := hU y hy
    have hk' := bits16 (show k < 16 by omega)
    simp only [geS, ble_f hk, Bool.cond_false, tb_eq]
    conv_rhs => rw [hk']
    unfold val
    generalize k.testBit 0 = k0, k.testBit 1 = k1, k.testBit 2 = k2, k.testBit 3 = k3
    cases k0 <;> cases k1 <;> cases k2 <;> cases k3 <;>
      simp only [Bool.cond_true, Bool.cond_false, land_bit, lor_bit, hu] <;>
      cases q.c0.testBit y <;> cases q.c1.testBit y <;> cases q.c2.testBit y <;> cases q.c3.testBit y <;> decide

theorem leS_bit (q : Pl) (k : Nat) {y : Nat} (hy : y < 4096) :
    (leS U q k).testBit y = decide (val q y ≤ k) := by
  show (U ^^^ geS U q (k + 1)).testBit y = _
  rw [Nat.testBit_xor, hU y hy, geS_bit hU q (k + 1) hy]
  by_cases h : k + 1 ≤ val q y <;> simp [h] <;> omega

theorem eqS_bit (q : Pl) (k : Nat) {y : Nat} (hy : y < 4096) :
    (eqS U q k).testBit y = decide (val q y = k) := by
  show (geS U q k &&& leS U q k).testBit y = _
  rw [Nat.testBit_and, geS_bit hU q k hy, leS_bit hU q k hy]
  by_cases h1 : k ≤ val q y <;> by_cases h2 : val q y ≤ k <;> simp [h1, h2] <;> omega

omit hU

theorem lgStep_spec (b : Nat) : ∀ k x, (x = 0 ∨ 2 ^ x ≤ b) → b < 2 ^ (x + 2 ^ k) →
    (lgStep b k x = 0 ∨ 2 ^ lgStep b k x ≤ b) ∧ b < 2 ^ (lgStep b k x + 1)
  | 0, x, h1, h2 => by simpa [lgStep] using ⟨h1, h2⟩
  | k + 1, x, h1, h2 => by
    rw [lgStep]
    simp only [sl]
    have e : Nat.shiftRight b (x + 2 ^ k) = b / 2 ^ (x + 2 ^ k) := Nat.shiftRight_eq_div_pow _ _
    by_cases hz : b < 2 ^ (x + 2 ^ k)
    · have h0 : Nat.shiftRight b (x + 2 ^ k) = 0 := by rw [e]; exact Nat.div_eq_of_lt hz
      have : Nat.beq (Nat.shiftRight b (Nat.add x (2 ^ k))) 0 = true := by
        show Nat.beq (Nat.shiftRight b (x + 2 ^ k)) 0 = true
        rw [h0]; rfl
      rw [this, Bool.cond_true]
      exact lgStep_spec b k x h1 hz
    · have h0 : Nat.shiftRight b (x + 2 ^ k) ≠ 0 := by
        rw [e]; exact Nat.pos_iff_ne_zero.1 ((Nat.div_pos_iff).2 ⟨by positivity, by omega⟩)
      have : Nat.beq (Nat.shiftRight b (Nat.add x (2 ^ k))) 0 = false := by
        show Nat.beq (Nat.shiftRight b (x + 2 ^ k)) 0 = false
        exact Bool.eq_false_iff.2 fun e' => h0 (Nat.eq_of_beq_eq_true e')
      rw [this, Bool.cond_false]
      refine lgStep_spec b k (x + 2 ^ k) (Or.inr (by omega)) ?_
      rw [show x + 2 ^ k + 2 ^ k = x + 2 ^ (k + 1) by rw [pow_succ]; omega]
      exact h2

set_option exponentiation.threshold 5000 in
theorem lg_spec {b : Nat} (h0 : 0 < b) (hb : b < 2 ^ 4096) : 2 ^ lg b ≤ b ∧ b < 2 ^ (lg b + 1) := by
  have := lgStep_spec b 12 0 (Or.inl rfl) (by show b < 2 ^ (0 + 2 ^ 12); exact hb)
  refine ⟨?_, this.2⟩
  rcases this.1 with h | h
  · show 2 ^ lgStep b 12 0 ≤ b
    rw [h, pow_zero]; exact h0
  · exact h

theorem anyL_complete (f : Nat → Bool) : ∀ (n C : Nat), C < 2 ^ n → C < 2 ^ 4096 → ∀ y0, C.testBit y0 = true →
    f y0 = true → anyL f n C = true
  | 0, C, h, _, y0, hy, _ => by
    have : C = 0 := by simpa using h
    subst this; simp at hy
  | n + 1, C, h, h4, y0, hy, hf => by
    have hC : C ≠ 0 := by rintro rfl; simp at hy
    have hbeq : Nat.beq C 0 = false := Bool.eq_false_iff.2 fun e => hC (Nat.eq_of_beq_eq_true e)
    rw [anyL, hbeq, Bool.cond_false]
    obtain ⟨l1, l2⟩ := lg_spec (Nat.pos_of_ne_zero hC) h4
    have hy0 : y0 ≤ lg C := by
      by_contra hc
      have : C < 2 ^ y0 := lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow this] at hy; exact absurd hy (by simp)
    by_cases he : y0 = lg C
    · subst he; simp [hf]
    · have hlt : y0 < lg C := lt_of_le_of_ne hy0 he
      have hln : lg C < n + 1 := by
        by_contra hc
        have : 2 ^ (n + 1) ≤ 2 ^ lg C := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hm : (Nat.mod C (Nat.shiftLeft 1 (lg C))).testBit y0 = true := by
        rw [sl]
        show (C % 2 ^ lg C).testBit y0 = true
        rw [Nat.testBit_mod_two_pow]; simp [hlt, hy]
      have hml : Nat.mod C (Nat.shiftLeft 1 (lg C)) < 2 ^ n := by
        rw [sl]
        show C % 2 ^ lg C < 2 ^ n
        exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) (by omega))
      have := anyL_complete f n _ hml (lt_of_le_of_lt (Nat.mod_le _ _) h4) y0 hm hf
      show (f (lg C) || anyL f n (Nat.mod C (Nat.shiftLeft 1 (lg C)))) = true
      rw [this, Bool.or_true]

end LeapsInBounds.Proofs.BookRamsey4722.No9B
