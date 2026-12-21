module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.StarBits
public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Star

open Finset Rows

theorem top_bit {C : ℕ} (h0 : C ≠ 0) (h4 : C < 2 ^ 4096) :
    C.testBit (No9B.lg C) = true ∧ ∀ t, C.testBit t = true → t ≤ No9B.lg C := by
  obtain ⟨l1, l2⟩ := No9B.lg_spec (Nat.pos_of_ne_zero h0) h4
  refine ⟨No9B.testBit_high l1 l2, fun t ht => ?_⟩
  by_contra hc
  have : C < 2 ^ t := lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_eq_false_of_lt this] at ht; exact Bool.false_ne_true ht

theorem mod_bit (C y t : ℕ) : (Nat.mod C (Nat.shiftLeft 1 y)).testBit t = (C.testBit t && decide (t < y)) := by
  rw [No9B.sl]; show (C % 2 ^ y).testBit t = _; rw [Nat.testBit_mod_two_pow, Bool.and_comm]

theorem top_lt {C n : ℕ} (h0 : C ≠ 0) (h4 : C < 2 ^ 4096) (hn : C < 2 ^ (n + 1)) :
    Nat.mod C (Nat.shiftLeft 1 (No9B.lg C)) < 2 ^ n := by
  obtain ⟨l1, -⟩ := No9B.lg_spec (Nat.pos_of_ne_zero h0) h4
  have hy : No9B.lg C ≤ n := by
    by_contra hc
    have : 2 ^ (n + 1) ≤ 2 ^ No9B.lg C := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [No9B.sl]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) hy)

theorem mod_lt4096 (C y : ℕ) (h4 : C < 2 ^ 4096) : Nat.mod C (Nat.shiftLeft 1 y) < 2 ^ 4096 :=
  lt_of_le_of_lt (Nat.mod_le _ _) h4

theorem beq0 {C : ℕ} (h : Nat.beq C 0 = false) : C ≠ 0 := fun e => by rw [e] at h; exact Bool.noConfusion h

theorem beq0' {C : ℕ} (h : Nat.beq C 0 = true) : C = 0 := Nat.eq_of_beq_eq_true h

theorem selL_mono (f : ℕ → Bool) : ∀ n C a t, a.testBit t = true → (selL f n C a).testBit t = true
  | 0, _, _, _, h => h
  | n + 1, C, a, t, h => by
    rw [selL]
    cases hC : Nat.beq C 0
    · rw [Bool.cond_false]
      apply selL_mono f n
      cases f (No9B.lg C)
      · exact h
      · rw [Bool.cond_true, lor_eq, Nat.testBit_or, h, Bool.true_or]
    · exact h

theorem selL_sub (f : ℕ → Bool) : ∀ n C a t, C < 2 ^ 4096 → (selL f n C a).testBit t = true →
    a.testBit t = true ∨ C.testBit t = true
  | 0, _, _, _, _, h => Or.inl h
  | n + 1, C, a, t, h4, h => by
    rw [selL] at h
    cases hC : Nat.beq C 0
    · rw [hC, Bool.cond_false] at h
      rcases selL_sub f n _ _ t (mod_lt4096 C _ h4) h with h | h
      · cases hf : f (No9B.lg C)
        · rw [hf, Bool.cond_false] at h; exact Or.inl h
        · rw [hf, Bool.cond_true, lor_eq, Nat.testBit_or, No9B.sl, Nat.testBit_two_pow] at h
          rcases Bool.or_eq_true_iff.1 h with h | h
          · exact Or.inl h
          · right; have := (top_bit (beq0 hC) h4).1; simp at h; rw [← h]; exact this
      · right; rw [mod_bit] at h; simp at h; exact h.1
    · rw [hC, Bool.cond_true] at h; exact Or.inl h

theorem selL_mem (f : ℕ → Bool) : ∀ n C a t, C < 2 ^ n → C < 2 ^ 4096 → C.testBit t = true → f t = true →
    (selL f n C a).testBit t = true
  | 0, C, _, t, hn, _, ht, _ => by
    have : C = 0 := by simpa using hn
    subst this; simp at ht
  | n + 1, C, a, t, hn, h4, ht, hf => by
    rw [selL]
    have hC0 : C ≠ 0 := fun e => by subst e; simp at ht
    have hC : Nat.beq C 0 = false := Bool.eq_false_iff.2 fun e => hC0 (beq0' e)
    rw [hC, Bool.cond_false]
    obtain ⟨htop, hle⟩ := top_bit hC0 h4
    rcases Nat.eq_or_lt_of_le (hle t ht) with e | e
    · apply selL_mono
      rw [← e, hf, Bool.cond_true, lor_eq, Nat.testBit_or, No9B.sl, Nat.testBit_two_pow]; simp
    · exact selL_mem f n _ _ t (top_lt hC0 h4 hn) (mod_lt4096 C _ h4) (by rw [mod_bit]; simp [ht, e]) hf

theorem allL_mem (f : ℕ → Bool) : ∀ n C, allL f n C = true → C < 2 ^ n → C < 2 ^ 4096 →
    ∀ t, C.testBit t = true → f t = true
  | 0, C, _, hn, _, t, ht => by
    have : C = 0 := by simpa using hn
    subst this; simp at ht
  | n + 1, C, h, hn, h4, t, ht => by
    rw [allL] at h
    have hC0 : C ≠ 0 := fun e => by subst e; simp at ht
    have hC : Nat.beq C 0 = false := Bool.eq_false_iff.2 fun e => hC0 (beq0' e)
    rw [hC, Bool.cond_false, Bool.and_eq_true] at h
    obtain ⟨htop, hle⟩ := top_bit hC0 h4
    rcases Nat.eq_or_lt_of_le (hle t ht) with e | e
    · rw [e]; exact h.1
    · exact allL_mem f n _ h.2 (top_lt hC0 h4 hn) (mod_lt4096 C _ h4) t (by rw [mod_bit]; simp [ht, e])

variable (d : Dat)

theorem zqs_form : ∀ n C, ∀ Z ∈ zqs d n C, Z = ⟨Z.z, popT d Z.z, cnt d Z.z, cnt d (d.FULL ^^^ Z.z)⟩
  | 0, _, Z, h => by simp [zqs] at h
  | n + 1, C, Z, h => by
    rw [zqs] at h
    cases hC : Nat.beq C 0
    · rw [hC, Bool.cond_false, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact zqs_form n _ Z h
    · rw [hC, Bool.cond_true] at h; simp at h

theorem zqs_mem : ∀ n C, C < 2 ^ n → C < 2 ^ 4096 → ∀ t, C.testBit t = true → ∃ Z ∈ zqs d n C, Z.z = t
  | 0, C, hn, _, t, ht => by
    have : C = 0 := by simpa using hn
    subst this; simp at ht
  | n + 1, C, hn, h4, t, ht => by
    rw [zqs]
    have hC0 : C ≠ 0 := fun e => by subst e; simp at ht
    have hC : Nat.beq C 0 = false := Bool.eq_false_iff.2 fun e => hC0 (beq0' e)
    rw [hC, Bool.cond_false]
    obtain ⟨htop, hle⟩ := top_bit hC0 h4
    rcases Nat.eq_or_lt_of_le (hle t ht) with e | e
    · exact ⟨_, List.mem_cons_self, e.symm⟩
    · obtain ⟨Z, hZ, hz⟩ := zqs_mem n _ (top_lt hC0 h4 hn) (mod_lt4096 C _ h4) t (by rw [mod_bit]; simp [ht, e])
      exact ⟨Z, List.mem_cons_of_mem _ hZ, hz⟩

def Tz (Pv : ℕ) (Z : ZQ) (w : ℕ) (p : ℕ × ℕ) : ℕ :=
  cond (bit Z.z w) (cond (Nat.ble p.1 3) (Nat.land Pv (rng d.U Z.q 0 (Nat.sub 3 p.1))) 0)
    (Nat.land (Nat.xor d.U Pv) (ge d.U Z.qc (Nat.sub (Nat.add 14 p.1) (Nat.add p.2 Z.pz))))

theorem supZ_len (Pv : ℕ) (Z : ZQ) : ∀ w0 (ps : List (ℕ × ℕ)) (as : List ℕ),
    (supZ d Pv Z w0 ps as).length = min ps.length as.length
  | _, [], _ => by simp [supZ]
  | _, _ :: _, [] => by simp [supZ]
  | w0, p :: ps, a :: as => by
    rw [supZ, List.length_cons, supZ_len Pv Z (w0 + 1) ps as]; simp [Nat.min_def]; split_ifs <;> omega

theorem supZ_get (Pv : ℕ) (Z : ZQ) : ∀ w0 (ps : List (ℕ × ℕ)) (as : List ℕ) k, k < ps.length → k < as.length →
    getL (supZ d Pv Z w0 ps as) k = Nat.lor (getL as k) (Tz d Pv Z (w0 + k) (ps.getD k (0, 0)))
  | _, [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | w0, p :: ps, a :: as, 0, _, _ => rfl
  | w0, p :: ps, a :: as, k + 1, h1, h2 => by
    rw [supZ]
    show getL (supZ d Pv Z (w0 + 1) ps as) k = _
    rw [supZ_get Pv Z (w0 + 1) ps as k (by simpa using h1) (by simpa using h2)]
    simp only [getL, List.getD_cons_succ]
    congr 2; omega

theorem supAll_len (Pv Dv : ℕ) (ps : List (ℕ × ℕ)) (hps : ps.length = 11) :
    ∀ (zs : List ZQ) (a : List ℕ), a.length = 11 → (supAll d Pv Dv ps zs a).length = 11
  | [], _, h => h
  | Z :: zs, a, h => by
    rw [supAll]
    apply supAll_len Pv Dv ps hps zs
    cases bit Dv Z.z
    · exact h
    · rw [Bool.cond_true, supZ_len, hps, h]; rfl

theorem supAll_zero (Pv Dv : ℕ) (ps : List (ℕ × ℕ)) (hps : ps.length = 11) {w y : ℕ} (hw : w < 11) :
    ∀ (zs : List ZQ) (a : List ℕ), a.length = 11 → (getL (supAll d Pv Dv ps zs a) w).testBit y = false →
      (getL a w).testBit y = false ∧ ∀ Z ∈ zs, Dv.testBit Z.z = true → (Tz d Pv Z w (ps.getD w (0, 0))).testBit y = false
  | [], a, _, h => ⟨h, fun _ h => absurd h (List.not_mem_nil)⟩
  | Z :: zs, a, ha, h => by
    rw [supAll] at h
    have hbit : bit Dv Z.z = Dv.testBit Z.z := bit_eq _ _
    cases hb : Dv.testBit Z.z
    · rw [hbit, hb, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := supAll_zero Pv Dv ps hps hw zs a ha h
      refine ⟨h1, fun Z' hZ' hD => ?_⟩
      rcases List.mem_cons.1 hZ' with rfl | hZ'
      · rw [hb] at hD; exact absurd hD Bool.false_ne_true
      · exact h2 Z' hZ' hD
    · rw [hbit, hb, Bool.cond_true] at h
      have hl : (supZ d Pv Z 0 ps a).length = 11 := by rw [supZ_len, hps, ha]; rfl
      obtain ⟨h1, h2⟩ := supAll_zero Pv Dv ps hps hw zs _ hl h
      rw [supZ_get d Pv Z 0 ps a w (by omega) (by omega), lor_eq, Nat.testBit_or, Nat.zero_add] at h1
      simp only [Bool.or_eq_false_iff] at h1
      refine ⟨h1.1, fun Z' hZ' hD => ?_⟩
      rcases List.mem_cons.1 hZ' with rfl | hZ'
      · exact h1.2
      · exact h2 Z' hZ' hD

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Star
