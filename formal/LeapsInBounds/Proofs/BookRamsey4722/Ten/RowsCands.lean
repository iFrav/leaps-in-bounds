module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsGuard

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem testBit_shift1025 (g t : Nat) : (g >>> 1025).testBit (1025 * t) = g.testBit (1025 * (t + 1)) := by
  rw [Nat.testBit_shiftRight]; congr 1; ring

theorem m1025 (t : Nat) : 1025 * (t + 1) = 1025 + 1025 * t := by ring

theorem exists_lt_succ {p : Nat → Prop} {n : Nat} : (∃ t < n + 1, p t) ↔ p 0 ∨ ∃ t < n, p (t + 1) := by
  constructor
  · rintro ⟨t, ht, hp⟩
    rcases t with _ | t
    · exact Or.inl hp
    · exact Or.inr ⟨t, by omega, hp⟩
  · rintro (h | ⟨t, ht, hp⟩)
    · exact ⟨0, by omega, h⟩
    · exact ⟨t + 1, by omega, hp⟩

theorem forall_lt_succ {p : Nat → Prop} {n : Nat} : (∀ t < n + 1, p t) ↔ p 0 ∧ ∀ t < n, p (t + 1) := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun t ht => h (t + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ t ht
    rcases t with _ | t
    · exact h0
    · exact h t (by omega)

theorem setOrG_testBit (Ps : List Nat) (g a y : Nat) :
    (setOrG Ps g a).testBit y = true ↔
      a.testBit y = true ∨ ∃ t < Ps.length, g.testBit (1025 * t) = true ∧ (getL Ps t).testBit y = true := by
  induction Ps generalizing g a with
  | nil => simp [setOrG]
  | cons P Ps ih =>
    simp only [setOrG, ih, List.length_cons, exists_lt_succ, m1025, getL, bit_eq]
    cases hg : g.testBit 0 <;> simp [Nat.testBit_or] ; tauto

theorem setAndG_testBit (Ps : List Nat) (g a y : Nat) :
    (setAndG Ps g a).testBit y = true ↔
      a.testBit y = true ∧ ∀ t < Ps.length, g.testBit (1025 * t) = true → (getL Ps t).testBit y = true := by
  induction Ps generalizing g a with
  | nil => simp [setAndG]
  | cons P Ps ih =>
    simp only [setAndG, ih, List.length_cons, forall_lt_succ, m1025, getL, bit_eq]
    cases hg : g.testBit 0 <;> simp [Nat.testBit_and] ; tauto

theorem tieBad_testBit (U : Nat) (Ps : List Nat) (prev brk a y : Nat) (hU : U.testBit y = true) :
    (tieBad U Ps prev brk a).testBit y = true ↔
      a.testBit y = true ∨ ∃ t < Ps.length, brk.testBit t = false ∧ (getL Ps t).testBit y = true ∧
        (if t = 0 then prev else getL Ps (t - 1)).testBit y = false := by
  induction Ps generalizing prev brk a with
  | nil => simp [tieBad]
  | cons P Ps ih =>
    simp only [tieBad, ih, List.length_cons, exists_lt_succ, getL, bit_eq]
    have e : ∀ t, (if t + 1 = 0 then prev else getL (P :: Ps) (t + 1 - 1)) = (if t = 0 then P else getL Ps (t - 1)) := by
      intro t; rcases t with _ | t <;> simp [getL]
    simp only [e, ite_true]
    cases hb : brk.testBit 0 <;>
      simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hU, Nat.add_comm] ; tauto

set_option exponentiation.threshold 30000 in
theorem guard_bit {p : Nat → Prop} [DecidablePred p] {t : Nat} (ht : t < 11) :
    ((pk 1025 11 (fun w => if p w then 0 else 2 ^ 1024)) >>> 1024).testBit (1025 * t) = !decide (p t) := by
  have hb : ∀ w < 11, (if p w then 0 else 2 ^ 1024 : Nat) < 2 ^ 1025 := by
    intro w _; split
    · positivity
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Nat.testBit_shiftRight, show 1024 + 1025 * t = 1025 * t + 1024 by ring, testBit_pk hb ht (by omega)]
  by_cases h : p t <;> simp [-Nat.reducePow, h, Nat.testBit_two_pow_self]

theorem candsOf_eq {d : Dat} {r b : Nat} (cw : ColWords d r b) (_hU : d.U = cU) (_hPS : d.PS = cPS)
    {kc : Nat → Nat} (hkc : ∀ w < 11, kc w < 2 ^ 1024) (Dp brk : Nat) :
    candsOf d Dp (pk 1025 11 kc) brk r =
      if ∀ w < 11, 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) ∨ 0 < kc w &&& b then
        some (((Dp >>> (2049 * r)) &&& d.U) &&&
          (d.U ^^^ setOrG d.PS ((pk 1025 11 (fun w => if 0 < kc w &&& b then 0 else 2 ^ 1024)) >>> 1024) 0) &&&
          setAndG d.PS ((pk 1025 11 (fun w => if 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) then 0 else 2 ^ 1024)) >>> 1024) d.U
          &&& (d.U ^^^ tieBad d.U d.PS 0 brk 0))
      else none := by
  unfold candsOf
  rw [masksFor_eq cw hkc]
  by_cases hc : ∀ w < 11, 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) ∨ 0 < kc w &&& b
  · rw [ite_eq_left hc, ite_eq_left hc]; rfl
  · rw [ite_eq_right hc, ite_eq_right hc]

set_option exponentiation.threshold 30000 in
theorem candsOf_testBit {d : Dat} {r b : Nat} (cw : ColWords d r b) (hU : d.U = cU) (hPS : d.PS = cPS)
    {kc : Nat → Nat} (hkc : ∀ w < 11, kc w < 2 ^ 1024) {Dp brk cs : Nat}
    (h : candsOf d Dp (pk 1025 11 kc) brk r = some cs) {y : Nat} (hy : y < 2048) :
    cs.testBit y = true ↔ Dp.testBit (2049 * r + y) = true ∧
      (∀ t < 11, ¬ 0 < kc t &&& b → y.testBit t = false) ∧
      (∀ t < 11, ¬ 0 < kc t &&& ((2 ^ 1024 - 1) ^^^ b) → y.testBit t = true) ∧
      ¬ ∃ t < 11, brk.testBit t = false ∧ y.testBit t = true ∧ (t = 0 ∨ y.testBit (t - 1) = false) := by
  rw [candsOf_eq cw hU hPS hkc] at h
  split at h
  · injection h with h; subst h
    have hUy : d.U.testBit y = true := by rw [hU, cU_testBit]; simp [hy]
    have key : ∀ A C D E : Bool, (A && true && (true ^^ C) && D && (true ^^ E)) = true ↔
        A = true ∧ ¬ C = true ∧ D = true ∧ ¬ E = true := by decide
    simp only [Nat.testBit_and, Nat.testBit_xor]
    rw [Nat.testBit_shiftRight, hUy, key, setOrG_testBit, setAndG_testBit,
      tieBad_testBit _ _ _ _ _ _ hUy, hPS, cPS_length, hUy, Nat.zero_testBit]
    simp only [Bool.false_eq_true, false_or, true_and]
    have e1 : (∃ t < 11, ((pk 1025 11 fun w => if 0 < kc w &&& b then 0 else 2 ^ 1024) >>> 1024).testBit (1025 * t) = true
        ∧ (getL cPS t).testBit y = true) ↔ ∃ t < 11, ¬ 0 < kc t &&& b ∧ y.testBit t = true := by
      apply exists_congr; intro t; constructor
      · rintro ⟨ht, h1, h2⟩; rw [guard_bit ht] at h1; rw [cPS_testBit ht hy] at h2
        exact ⟨ht, by simpa using h1, h2⟩
      · rintro ⟨ht, h1, h2⟩; refine ⟨ht, ?_, ?_⟩
        · rw [guard_bit ht]; simpa using h1
        · rw [cPS_testBit ht hy]; exact h2
    have e2 : (∀ t < 11, ((pk 1025 11 fun w => if 0 < kc w &&& ((2 ^ 1024 - 1) ^^^ b) then 0 else 2 ^ 1024) >>> 1024).testBit
        (1025 * t) = true → (getL cPS t).testBit y = true) ↔
        ∀ t < 11, ¬ 0 < kc t &&& ((2 ^ 1024 - 1) ^^^ b) → y.testBit t = true := by
      apply forall_congr'; intro t; constructor
      · intro h1 ht h2; have := h1 ht (by rw [guard_bit ht]; simpa using h2); rwa [cPS_testBit ht hy] at this
      · intro h1 ht h2; rw [guard_bit ht] at h2; rw [cPS_testBit ht hy]; exact h1 ht (by simpa using h2)
    have e3 : (∃ t < 11, brk.testBit t = false ∧ (getL cPS t).testBit y = true ∧
        (if t = 0 then 0 else getL cPS (t - 1)).testBit y = false) ↔
        ∃ t < 11, brk.testBit t = false ∧ y.testBit t = true ∧ (t = 0 ∨ y.testBit (t - 1) = false) := by
      apply exists_congr; intro t; constructor
      · rintro ⟨ht, h1, h2, h3⟩; rw [cPS_testBit ht hy] at h2
        refine ⟨ht, h1, h2, ?_⟩
        by_cases h0 : t = 0
        · exact Or.inl h0
        · rw [ite_eq_right h0, cPS_testBit (by omega) hy] at h3; exact Or.inr h3
      · rintro ⟨ht, h1, h2, h3⟩; refine ⟨ht, h1, by rw [cPS_testBit ht hy]; exact h2, ?_⟩
        by_cases h0 : t = 0
        · rw [ite_eq_left h0]; exact Nat.zero_testBit _
        · rw [ite_eq_right h0, cPS_testBit (by omega) hy]; exact h3.resolve_left h0
    rw [e1, e2, e3]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun t ht hn => ?_, h3, h4⟩
      cases hyt : y.testBit t
      · rfl
      · exact absurd ⟨t, ht, hn, hyt⟩ h2
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, h3, h4⟩
      rintro ⟨t, ht, hn, hyt⟩; rw [h2 t ht hn] at hyt; exact Bool.false_ne_true hyt
  · simp at h

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
