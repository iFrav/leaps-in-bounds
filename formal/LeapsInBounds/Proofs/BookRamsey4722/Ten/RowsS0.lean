module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsDrop

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

theorem pk_const_testBit {k n v p : Nat} (hk : 0 < k) (hv : v < 2 ^ k) :
    (pk k n (fun _ => v)).testBit p = (decide (p < k * n) && v.testBit (p % k)) := by
  by_cases hp : p < k * n
  · obtain ⟨he, hw, hj⟩ := pos_split hk hp
    conv_lhs => rw [he]
    rw [testBit_pk (fun _ _ => hv) hw hj]; simp [hp]
  · rw [testBit_pk_high (fun _ _ => hv) (by omega)]; simp [hp]

theorem cG0_pk : cG0 = pk 2049 10 (fun _ => 2 ^ 2048) := by decide +kernel

theorem getL_ge : ∀ (l : List Nat) (s : Nat), l.length ≤ s → getL l s = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: l, s + 1, h => getL_ge l s (by simp at h; omega)

theorem cLEV_length : cLEV.length = 12 := by
  have h := levOK_true; unfold levOK at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1

set_option exponentiation.threshold 30000 in
theorem cLEV_lt_all (s : Nat) : getL cLEV s < 2 ^ 2048 := by
  by_cases hs : s < 12
  · exact cLEV_lt s hs
  · rw [getL_ge _ _ (by rw [cLEV_length]; omega)]; exact Nat.two_pow_pos _

theorem testBit_foldl_rows (g : Nat → Nat) (l : List Nat) (a p : Nat) :
    (l.foldl (fun a r => a ||| (g r <<< (2049 * r))) a).testBit p = true ↔
      a.testBit p = true ∨ ∃ r ∈ l, 2049 * r ≤ p ∧ (g r).testBit (p - 2049 * r) = true := by
  induction l generalizing a with
  | nil => simp
  | cons r l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨r', hr', h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, Or.inl rfl, h1, h2⟩
      · exact Or.inr ⟨r', Or.inr hr', h1, h2⟩
    · rintro (h | ⟨r', (rfl | hr'), h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨r', hr', h1, h2⟩

theorem uOf_s0 (j : Nat) : uOf s0 j = true := by simp [uOf, s0]

set_option exponentiation.threshold 30000 in

theorem enc_s0B {cs : List Nat} {LO HI ok8 ok9 ok10 : Nat} (hok : (ok8 ||| ok9 ||| ok10) < 2 ^ 1024) :
    EncB LO HI (ok8 ||| ok9 ||| ok10) (fun j => getL cs j) (s0Of cs ok8 ok9 ok10) s0 := by
  have hall : (2 : Nat) ^ 2048 - 1 < 2 ^ 2049 := by
    have : (2 : Nat) ^ 2048 < 2 ^ 2049 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    show cL0.testBit p = _
    rw [cL0_eq, blk_eq_pk (k := 2049) hall, pk_const_testBit (by omega) hall, Nat.testBit_two_pow_sub_one,
      uOf_s0]
    by_cases hp : p < 20490 <;> simp [hp]
  · intro p
    show cG0.testBit p = _
    rw [cG0_pk, pk_const_testBit (by omega) (Nat.pow_lt_pow_right (by omega) (by omega)), Nat.testBit_two_pow,
      uOf_s0]
    by_cases hp : p < 20490 <;> simp [hp] ; omega
  · intro i; show (0 : Nat).testBit i = _; simp [uOf_s0]
  · intro p; show (0 : Nat).testBit p = _; simp [uOf_s0]
  · intro p hp
    have key := (testBit_foldl_rows (fun r => getL cLEV (getL cs r)) (List.range 10) 0 p).1 hp
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at key
    obtain ⟨r, hr, h1, h2⟩ := key
    have hlt : p - 2049 * r < 2048 := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (cLEV_lt_all _)
        (Nat.pow_le_pow_right (by omega) (by omega)))] at h2
      exact absurd h2 (by simp)
    refine ⟨by omega, by omega, uOf_s0 _⟩
  · intro j hj _ y hy hc _
    show ((List.range 10).foldl (fun a r => a ||| (getL cLEV (getL cs r) <<< (2049 * r))) 0).testBit
      (2049 * j + y) = true
    rw [testBit_foldl_rows]
    right
    refine ⟨j, List.mem_range.2 hj, by omega, ?_⟩
    have hcj : getL cs j < 12 := by have := cnt11_le y; simp only at hc; omega
    simp only at hc
    rw [show 2049 * j + y - 2049 * j = y by omega, cLEV_testBit hcj hy, pc11_eq hy, hc]
    simp
  · refine ⟨(show (1 : Nat).testBit 0 = true by decide), fun t _ _ _ i _ hui => ?_⟩
    rw [uOf_s0] at hui; exact absurd hui (by simp)
  · refine ⟨fun _ => ok8 ||| ok9 ||| ok10, ?_, fun _ _ => hok, fun w _ m _ hm _ => hm⟩
    show repK (ok8 ||| ok9 ||| ok10) = _
    exact repK_pk (by have : (2 : Nat) ^ 1024 < 2 ^ 1025 := p1024; omega)
  · intro a b t _ _ _; show (0 : Nat).testBit _ = _; simp [uOf_s0]
  · intro p; show (0 : Nat).testBit p = _; simp [uOf_s0]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
