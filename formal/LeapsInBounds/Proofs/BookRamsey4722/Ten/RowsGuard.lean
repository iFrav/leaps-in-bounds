module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsPack

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem pk_ext {k n : Nat} {a b : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ k) (hb : ∀ w < n, b w < 2 ^ k) :
    pk k n a = pk k n b ↔ ∀ w < n, a w = b w := by
  constructor
  · intro h w hw
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < k
    · rw [← testBit_pk ha hw hj, ← testBit_pk hb hw hj, h]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (ha w hw) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb w hw) (Nat.pow_le_pow_right (by omega) (by omega)))]
  · intro h
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pk]
      rw [ih (fun w hw => ha w (by omega)) (fun w hw => hb w (by omega)) (fun w hw => h w (by omega)),
        h n (by omega)]

theorem pk_congr {k n : Nat} {a b : Nat → Nat} (h : ∀ w < n, a w = b w) : pk k n a = pk k n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [ih (fun w hw => h w (by omega)), h n (by omega)]

theorem guard_block {m a : Nat} (ha : a < 2 ^ m) :
    (a + (2 ^ m - 1)) &&& 2 ^ m = if 0 < a then 2 ^ m else 0 := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases him : m = i
  · subst him
    split
    · rename_i h0
      rw [Nat.testBit_two_pow_self]
      have h1 : 2 ^ m ≤ a + (2 ^ m - 1) := by omega
      have h2 : a + (2 ^ m - 1) < 2 ^ m + 2 ^ m := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : (a + (2 ^ m - 1)) / 2 ^ m = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      simp [hd]
    · rename_i h0
      have : a = 0 := by omega
      subst this
      rw [Nat.zero_add, Nat.testBit_two_pow_sub_one]; simp
  · split
    · rw [Nat.testBit_two_pow]; simp [him]
    · simp [him]

theorem guard_word {m n : Nat} {a : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ m) :
    (pk (m + 1) n a + pk (m + 1) n (fun _ => 2 ^ m - 1)) &&& pk (m + 1) n (fun _ => 2 ^ m) =
      pk (m + 1) n (fun w => if 0 < a w then 2 ^ m else 0) := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have hs : ∀ w < n, a w + (2 ^ m - 1) < 2 ^ (m + 1) := by
    intro w hw; have := ha w hw; rw [Nat.pow_succ]; omega
  rw [pk_add, pk_and (by omega) hs (fun _ _ => by rw [Nat.pow_succ]; omega)]
  exact pk_congr fun w hw => guard_block (ha w hw)

theorem ite_or_ite {p q : Prop} [Decidable p] [Decidable q] (v : Nat) :
    ((if p then v else 0) ||| (if q then v else 0)) = if p ∨ q then v else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_xor_ite {p : Prop} [Decidable p] (v : Nat) :
    (v ^^^ (if p then v else 0)) = if p then 0 else v := by
  by_cases hp : p <;> simp [hp]

structure ColWords (d : Dat) (r b : Nat) : Prop where
  hb : b < 2 ^ 1024
  ones : d.ONESK = pk 1025 11 (fun _ => 2 ^ 1024 - 1)
  gk : d.GK = pk 1025 11 (fun _ => 2 ^ 1024)
  b1 : (rmAt d.RMS r).B1 = pk 1025 11 (fun _ => b)
  b0 : (rmAt d.RMS r).B0 = pk 1025 11 (fun _ => (2 ^ 1024 - 1) ^^^ b)

set_option exponentiation.threshold 30000 in

theorem masksFor_eq {d : Dat} {r b : Nat} (cw : ColWords d r b) {kc : Nat → Nat} (hkc : ∀ w < 11, kc w < 2 ^ 1024) :
    masksFor d (pk 1025 11 kc) r =
      if ∀ w < 11, 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) ∨ 0 < kc w &&& b then
        some (pk 1025 11 (fun w => if 0 < kc w &&& b then 0 else 2 ^ 1024),
              pk 1025 11 (fun w => if 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) then 0 else 2 ^ 1024))
      else none := by
  have hp : (0 : Nat) < 2 ^ 1024 := Nat.two_pow_pos _
  have hb' : ∀ w < 11, (fun _ => b) w < 2 ^ 1025 := fun _ _ => by
    show b < 2 ^ 1025; have := cw.hb; omega
  have hnb : (2 ^ 1024 - 1) ^^^ b < 2 ^ 1024 := Nat.xor_lt_two_pow (by omega) cw.hb
  have hk' : ∀ w < 11, kc w < 2 ^ 1025 := fun w hw => by have := hkc w hw; omega
  have h1 : ∀ w < 11, kc w &&& b < 2 ^ 1024 := fun w hw => lt_of_le_of_lt Nat.and_le_left (hkc w hw)
  have h0 : ∀ w < 11, kc w &&& ((2 ^ 1024 - 1) ^^^ b) < 2 ^ 1024 :=
    fun w hw => lt_of_le_of_lt Nat.and_le_left (hkc w hw)
  unfold masksFor
  simp only [cw.b1, cw.b0, cw.ones, cw.gk, land_eq, lor_eq, xor_eq, Nat.add_eq]
  rw [pk_and (by omega) hk' hb', pk_and (by omega) hk' (fun _ _ => by show _ < 2 ^ 1025; omega)]
  rw [guard_word (m := 1024) h1, guard_word (m := 1024) h0]
  have hite : ∀ (p : Prop) [Decidable p], (if p then 2 ^ 1024 else 0 : Nat) < 2 ^ 1025 := by
    intro p _; split <;> omega
  rw [pk_or (by omega) (fun w _ => hite _) (fun w _ => hite _)]
  simp only [ite_or_ite]
  have hbeq : Nat.beq (pk 1025 11 fun w => if 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) ∨ 0 < kc w &&& b then 2 ^ 1024 else 0)
      (pk 1025 11 fun _ => 2 ^ 1024) = decide (∀ w < 11, 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) ∨ 0 < kc w &&& b) := by
    have := pk_ext (k := 1025) (n := 11) (a := fun w => if 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) ∨ 0 < kc w &&& b
      then 2 ^ 1024 else 0) (b := fun _ => 2 ^ 1024) (fun w _ => hite _) (fun _ _ => by omega)
    apply Bool.eq_iff_iff.mpr
    rw [Nat.beq_eq, decide_eq_true_iff, this]
    constructor
    · intro h w hw; have := h w hw; split at this <;> [assumption; omega]
    · intro h w hw; rw [ite_eq_left (h w hw)]
  rw [hbeq]
  split
  · rename_i hall
    simp only [decide_eq_true hall, Bool.cond_true]
    rw [pk_xor (by omega) (fun _ _ => by omega) (fun w _ => hite _),
      pk_xor (by omega) (fun _ _ => by omega) (fun w _ => hite _)]
    simp only [ite_xor_ite]
  · rename_i hall
    simp only [decide_eq_false hall, Bool.cond_false]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
