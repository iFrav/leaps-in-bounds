module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsConst
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def pk (k : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, c => pk k n c + 2 ^ (k * n) * c n

theorem pk_lt {k n : Nat} {c : Nat → Nat} (h : ∀ w < n, c w < 2 ^ k) : pk k n c < 2 ^ (k * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih (fun w hw => h w (by omega))
    have h2 := h n (by omega)
    simp only [pk]
    calc pk k n c + 2 ^ (k * n) * c n < 2 ^ (k * n) + 2 ^ (k * n) * c n := by omega
      _ = 2 ^ (k * n) * (c n + 1) := by ring
      _ ≤ 2 ^ (k * n) * 2 ^ k := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (k * (n + 1)) := by rw [← Nat.pow_add]; ring_nf

theorem testBit_pk {k n : Nat} {c : Nat → Nat} (h : ∀ w < n, c w < 2 ^ k) {w j : Nat} (hw : w < n) (hj : j < k) :
    (pk k n c).testBit (k * w + j) = (c w).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pk]
    have hlt := pk_lt (k := k) (n := n) (c := c) (fun v hv => h v (by omega))
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hwn : w < n
    · have : k * w + j < k * n := by
        calc k * w + j < k * w + k := by omega
          _ = k * (w + 1) := by ring
          _ ≤ k * n := Nat.mul_le_mul_left _ hwn
      rw [ite_eq_left this]; exact ih (fun v hv => h v (by omega)) hwn
    · have hwe : w = n := by omega
      subst hwe
      rw [ite_eq_right (by omega), show k * w + j - k * w = j by omega]

theorem testBit_pk_high {k n : Nat} {c : Nat → Nat} (h : ∀ w < n, c w < 2 ^ k) {i : Nat} (hi : k * n ≤ i) :
    (pk k n c).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (pk_lt h) (Nat.pow_le_pow_right (by omega) hi))

theorem pos_split {k n i : Nat} (hk : 0 < k) (hi : i < k * n) : i = k * (i / k) + i % k ∧ i / k < n ∧ i % k < k :=
  ⟨(Nat.div_add_mod i k).symm, Nat.div_lt_of_lt_mul hi, Nat.mod_lt _ hk⟩

theorem pk_add (k n : Nat) (a b : Nat → Nat) : pk k n a + pk k n b = pk k n (fun w => a w + b w) := by
  induction n with
  | zero => simp [pk]
  | succ n ih => simp only [pk, ← ih]; ring

theorem pk_bitwise {k n : Nat} (hk : 0 < k) {a b : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ k) (hb : ∀ w < n, b w < 2 ^ k)
    (op : Nat → Nat → Nat) (f : Bool → Bool → Bool) (hop : ∀ x y i, (op x y).testBit i = f (x.testBit i) (y.testBit i))
    (hf : f false false = false) (hab : ∀ w < n, op (a w) (b w) < 2 ^ k) :
    op (pk k n a) (pk k n b) = pk k n (fun w => op (a w) (b w)) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [hop]
  by_cases hi : i < k * n
  · obtain ⟨he, hw, hj⟩ := pos_split hk hi
    rw [he, testBit_pk ha hw hj, testBit_pk hb hw hj, testBit_pk hab hw hj, hop]
  · rw [testBit_pk_high ha (by omega), testBit_pk_high hb (by omega), testBit_pk_high hab (by omega), hf]

theorem pk_and {k n : Nat} (hk : 0 < k) {a b : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ k) (hb : ∀ w < n, b w < 2 ^ k) :
    pk k n a &&& pk k n b = pk k n (fun w => a w &&& b w) :=
  pk_bitwise hk ha hb _ (· && ·) Nat.testBit_and rfl
    (fun w hw => lt_of_le_of_lt Nat.and_le_left (ha w hw))

theorem pk_or {k n : Nat} (hk : 0 < k) {a b : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ k) (hb : ∀ w < n, b w < 2 ^ k) :
    pk k n a ||| pk k n b = pk k n (fun w => a w ||| b w) :=
  pk_bitwise hk ha hb _ (· || ·) Nat.testBit_or rfl (fun w hw => Nat.or_lt_two_pow (ha w hw) (hb w hw))

theorem pk_xor {k n : Nat} (hk : 0 < k) {a b : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ k) (hb : ∀ w < n, b w < 2 ^ k) :
    pk k n a ^^^ pk k n b = pk k n (fun w => a w ^^^ b w) :=
  pk_bitwise hk ha hb _ (· ^^ ·) Nat.testBit_xor rfl (fun w hw => Nat.xor_lt_two_pow (ha w hw) (hb w hw))

theorem blk_eq_pk {k n : Nat} {v : Nat} (hv : v < 2 ^ k) : blk n (fun w => k * w) v = pk k n (fun _ => v) := by
  unfold blk
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pk, Nat.shiftLeft_eq, Nat.mul_comm v]
    have hlt := pk_lt (k := k) (n := n) (c := fun _ => v) (fun _ _ => hv)
    rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hlt, Nat.lor_comm]

theorem guard_carry {m n : Nat} {a : Nat → Nat} (ha : ∀ w < n, a w < 2 ^ m) {w : Nat} (hw : w < n) :
    (pk (m + 1) n a + pk (m + 1) n (fun _ => 2 ^ m - 1)).testBit ((m + 1) * w + m) = decide (0 < a w) := by
  have hb : ∀ v < n, a v + (2 ^ m - 1) < 2 ^ (m + 1) := by
    intro v hv; have := ha v hv; have : 0 < 2 ^ m := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
  rw [pk_add, testBit_pk hb hw (by omega)]
  have h1 := ha w hw
  by_cases h0 : a w = 0
  · rw [h0, Nat.zero_add, Nat.testBit_two_pow_sub_one]; simp
  · have hge : 2 ^ m ≤ a w + (2 ^ m - 1) := by have : 0 < 2 ^ m := Nat.two_pow_pos m; omega
    have hlt : a w + (2 ^ m - 1) < 2 ^ (m + 1) := hb w hw
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hd : (a w + (2 ^ m - 1)) / 2 ^ m = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.pow_succ] at hlt; omega
    rw [hd]; simp; omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
