module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsWin

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem nbeq_false (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, Ne, Nat.beq_eq]

theorem pk_zero (k n : Nat) : pk k n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pk, ih]

theorem pk_single {k n r v : Nat} (hr : r < n) : pk k n (fun j => if j = r then v else 0) = 2 ^ (k * r) * v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pk]
    by_cases h : r < n
    · rw [ih h, ite_eq_right (by omega), Nat.mul_zero, Nat.add_zero]
    · have : r = n := by omega
      subst this
      rw [ite_eq_left rfl, pk_congr (b := fun _ => 0) (fun j hj => ite_eq_right (by omega)), pk_zero, Nat.zero_add]

theorem shiftLeft_single {k n r v : Nat} (hr : r < n) : v <<< (k * r) = pk k n (fun j => if j = r then v else 0) := by
  rw [pk_single hr, Nat.shiftLeft_eq, Nat.mul_comm]

theorem mul_pk_one (c k n : Nat) : c * pk k n (fun _ => 1) = pk k n (fun _ => c) := by
  induction n with
  | zero => simp [pk]
  | succ n ih => simp only [pk]; rw [Nat.mul_add, ih]; ring

set_option exponentiation.threshold 30000 in
theorem cREP_pk : cREP = pk 2049 10 (fun _ => 1) := by
  rw [cREP_eq, blk_eq_pk (by norm_num)]

theorem testBit_shiftLeft_cU (s p : Nat) : (cU <<< s).testBit p = decide (s ≤ p ∧ p < s + 2048) := by
  rw [Nat.testBit_shiftLeft, cU_testBit]
  by_cases h : s ≤ p <;> simp [h] ; omega

theorem testBit_foldl_blocks (c : Nat → Bool) (l : List Nat) (a p : Nat) :
    (l.foldl (fun a j => bif c j then a ||| (cU <<< (2049 * j)) else a) a).testBit p = true ↔
      a.testBit p = true ∨ ∃ j ∈ l, c j = true ∧ 2049 * j ≤ p ∧ p < 2049 * j + 2048 := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih]
    cases hc : c j
    · simp [hc]
    · simp only [Bool.cond_true, Nat.testBit_or, testBit_shiftLeft_cU, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨j', hj', hc', hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, Or.inl rfl, hc, h⟩
        · exact Or.inr ⟨j', Or.inr hj', hc', hp⟩
      · rintro (h | ⟨j', (rfl | hj'), hc', hp⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hp)
        · exact Or.inr ⟨j', hj', hc', hp⟩

theorem blocksBit_testBit (r t : Nat) (f : Nat → Nat) {j y : Nat} (hj : j < 10) (hy : y < 2048) :
    (blocksBit r t f).testBit (2049 * j + y) = (!(j == r) && (f j).testBit t) := by
  have key := testBit_foldl_blocks (fun j => !Nat.beq j r && bit (f j) t) (List.range 10) 0 (2049 * j + y)
  have hdef : blocksBit r t f = (List.range 10).foldl
      (fun a j => bif !Nat.beq j r && bit (f j) t then a ||| (cU <<< (2049 * j)) else a) 0 := rfl
  rw [hdef]
  apply Bool.eq_iff_iff.mpr
  rw [key]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, bit_eq, Bool.and_eq_true,
    Bool.not_eq_true', nbeq_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨j', hj', ⟨hne, hb⟩, hp1, hp2⟩
    have : j' = j := by omega
    subst this; exact ⟨hne, hb⟩
  · rintro ⟨hne, hb⟩
    exact ⟨j, hj, ⟨hne, hb⟩, by omega, by omega⟩

theorem blocksBit_guard (r t : Nat) (f : Nat → Nat) (j : Nat) :
    (blocksBit r t f).testBit (2049 * j + 2048) = false := by
  have key := testBit_foldl_blocks (fun j => !Nat.beq j r && bit (f j) t) (List.range 10) 0 (2049 * j + 2048)
  have hdef : blocksBit r t f = (List.range 10).foldl
      (fun a j => bif !Nat.beq j r && bit (f j) t then a ||| (cU <<< (2049 * j)) else a) 0 := rfl
  rw [hdef]
  cases h : ((List.range 10).foldl
      (fun a j => bif !Nat.beq j r && bit (f j) t then a ||| (cU <<< (2049 * j)) else a) 0).testBit (2049 * j + 2048)
  · rfl
  · exfalso
    rw [key] at h
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h
    obtain ⟨j', _, _, h1, h2⟩ := h; omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
