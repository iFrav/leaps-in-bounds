module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsStep

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset Tabs

theorem uOf_false' {s : State} {i : Nat} (hi : i < 10) : uOf s i = false ↔ (⟨i, hi⟩ : Fin 10) ∈ s.P := by
  simp [uOf, hi]

theorem xOf_fin' (s : State) (i : Fin 10) : xOf s i = mskF (s.X i) := by simp [xOf, i.isLt]

theorem place_X_ne {s : State} {r i : Fin 10} {x : Finset (Fin 11)} (h : i ≠ r) : (s.place r x).X i = s.X i := by
  simp [State.place, Function.update_of_ne h]

theorem iff_of_or' {A B : Prop} (h : A ∧ B ∨ ¬A ∧ ¬B) : (A ↔ B) := by tauto

theorem place_X_self {s : State} {r : Fin 10} {x : Finset (Fin 11)} : (s.place r x).X r = x := by
  simp [State.place]

set_option exponentiation.threshold 30000 in

theorem cands_drop_mkDat {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {okm : Nat} {c : Nat → Nat} {I : Inst} {st : St} {s : State} {r : Fin 10} {cs : Nat}
    (hE : EncB LO HI okm c st s) (hr : r ∉ s.P)
    (hokm : ∀ f ∈ ({8, 9, 10} : Finset ℕ), ∀ m ∈ (tabOf LO HI ok8 ok9 ok10).okmf f, okm.testBit (enc m) = true)
    (hcI : ∀ j : Fin 10, (c j : ℤ) = I.c j)
    (hc : candsOf (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st.Dp st.K st.brk r = some cs)
    (x : Finset (Fin 11)) (hx : (x.card : ℤ) = I.c r) (htie : TieOK s x) (hb : cs.testBit (mskF x) = false) :
    NodeDead I (tabOf LO HI ok8 ok9 ok10) (s.place r x) := by
  obtain ⟨_, _, _, _, hD, hB, hK, _, _⟩ := hE
  obtain ⟨kc, hKeq, hkc, hkgood⟩ := hK
  rw [hKeq] at hc
  have cw := colWords_mkDat (adj := adj) (deg := deg) (LO := LO) (HI := HI) (ok8 := ok8) (ok9 := ok9)
    (ok10 := ok10) (auts := auts) (cap := cap) r.isLt
  have hy : mskF x < 2048 := mskF_lt' x
  have key := candsOf_testBit cw rfl rfl hkc hc hy
  rw [hb] at key
  have hnot : ¬ (st.Dp.testBit (2049 * r.val + mskF x) = true ∧
      (∀ t < 11, ¬ 0 < kc t &&& getL cPS10 r.val → (mskF x).testBit t = false) ∧
      (∀ t < 11, ¬ 0 < kc t &&& ((2 ^ 1024 - 1) ^^^ getL cPS10 r.val) → (mskF x).testBit t = true) ∧
      ¬ ∃ t < 11, st.brk.testBit t = false ∧ (mskF x).testBit t = true ∧
        (t = 0 ∨ (mskF x).testBit (t - 1) = false)) := fun h => absurd (key.mpr h) (by simp)
  have hu := uOf_r' hr
  have hrx : (s.place r x).X r = x := place_X_self

  by_cases hA : st.Dp.testBit (2049 * r.val + mskF x) = true
  swap
  · have hcard : cnt11 (mskF x) = c r := by
      have := hcI r; rw [← card_cnt11]; omega
    have hng : ¬ Good LO HI (uOf s) (xOf s) r (mskF x) := fun hg => hA (hD.2 r r.isLt hu _ hy hcard hg)
    simp only [Good, not_forall] at hng
    obtain ⟨i, hi, hui, hviol⟩ := hng
    have hmem : (⟨i, hi⟩ : Fin 10) ∈ s.P := (uOf_false' hi).1 hui
    have hir : (⟨i, hi⟩ : Fin 10) ≠ r := fun e => hr (e ▸ hmem)
    refine Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, Finset.mem_insert_of_mem hmem, r, Finset.mem_insert_self _ _, hir, ?_⟩))
    rw [place_X_ne hir, hrx, card_cnt11, mskF_inter, ← xOf_fin']
    exact hviol

  have colcut : ∀ (t : Fin 11) (val : Bool), (t ∈ x ↔ val = true) →
      (∀ m : Finset (Fin 10), (enc m).testBit r.val = val → (kc t.val).testBit (enc m) = true → False) →
      NodeDead I (tabOf LO HI ok8 ok9 ok10) (s.place r x) := by
    intro t val hval hkill
    refine Or.inr (Or.inl ⟨t, fun f hf m hm => ?_⟩)
    by_contra hno
    push Not at hno
    apply hkill m
    · rw [testBit_enc_fin]
      have e := iff_of_or' (hno r (Finset.mem_insert_self _ _))
      rw [hrx] at e
      cases val <;> simp_all
    · apply hkgood t.val t.isLt (enc m) (enc_lt m) (hokm f hf m hm)
      intro i hi hui
      have hmem : (⟨i, hi⟩ : Fin 10) ∈ s.P := (uOf_false' hi).1 hui
      have hir : (⟨i, hi⟩ : Fin 10) ≠ r := fun e => hr (e ▸ hmem)
      have e := iff_of_or' (hno ⟨i, hi⟩ (Finset.mem_insert_of_mem hmem))
      rw [place_X_ne hir] at e
      rw [show (enc m).testBit i = (enc m).testBit (⟨i, hi⟩ : Fin 10) from rfl, testBit_enc_fin,
        show xOf s i = xOf s (⟨i, hi⟩ : Fin 10) from rfl, xOf_fin', tbit_mskF_fin]
      exact decide_eq_decide.mpr e
  have hall : ∀ m : Finset (Fin 10), (2 ^ 1024 - 1 : Nat).testBit (enc m) = true := by
    intro m; rw [Nat.testBit_two_pow_sub_one]; simp [enc_lt m]
  by_cases hB0 : ∀ t < 11, ¬ 0 < kc t &&& getL cPS10 r.val → (mskF x).testBit t = false
  swap
  · simp only [not_forall] at hB0
    obtain ⟨t, ht, hz, hxt⟩ := hB0
    have hxt' : (mskF x).testBit t = true := by simpa using hxt
    apply colcut ⟨t, ht⟩ true
    · have h := tbit_mskF_fin x ⟨t, ht⟩; simp only at h; rw [hxt'] at h; simpa using h.symm
    · intro m hm hk
      apply hz
      apply Nat.pos_of_ne_zero; intro h0
      have := congrArg (fun v => v.testBit (enc m)) h0
      simp only [Nat.testBit_and, hk, cPS10_testBit r.isLt (enc_lt m), hm, Nat.zero_testBit] at this
      exact absurd this (by simp)
  by_cases hB1 : ∀ t < 11, ¬ 0 < kc t &&& ((2 ^ 1024 - 1) ^^^ getL cPS10 r.val) → (mskF x).testBit t = true
  swap
  · simp only [not_forall] at hB1
    obtain ⟨t, ht, hz, hxt⟩ := hB1
    have hxt' : (mskF x).testBit t = false := by simpa using hxt
    apply colcut ⟨t, ht⟩ false
    · have h := tbit_mskF_fin x ⟨t, ht⟩; simp only at h; rw [hxt'] at h; simpa using h.symm
    · intro m hm hk
      apply hz
      apply Nat.pos_of_ne_zero; intro h0
      have := congrArg (fun v => v.testBit (enc m)) h0
      simp only [Nat.testBit_and, Nat.testBit_xor, hk, hall m, cPS10_testBit r.isLt (enc_lt m), hm,
        Nat.zero_testBit] at this
      exact absurd this (by simp)

  exfalso
  apply hnot
  refine ⟨hA, hB0, hB1, ?_⟩
  rintro ⟨t, ht, hbrk, hxt, ht0⟩
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0; rw [hB.1] at hbrk; exact absurd hbrk (by simp)
  · have hagree := hB.2 t hpos ht hbrk
    have hw : (t - 1) + 1 < 11 := by omega
    have hfe : (⟨(t - 1) + 1, hw⟩ : Fin 11) = ⟨t, ht⟩ := Fin.ext (by simp only; omega)
    have hpre : ∀ i ∈ s.P, ((⟨t - 1, by omega⟩ : Fin 11) ∈ s.X i ↔ (⟨(t - 1) + 1, hw⟩ : Fin 11) ∈ s.X i) := by
      intro i hi
      have h1 := hagree i i.isLt ((uOf_false' i.isLt).2 (by simpa using hi))
      rw [xOf_fin'] at h1
      have e1 := tbit_mskF_fin (s.X i) ⟨t - 1, by omega⟩
      have e2 := tbit_mskF_fin (s.X i) ⟨t, ht⟩
      simp only at e1 e2
      rw [e1, e2] at h1
      rw [hfe]
      exact decide_eq_decide.mp h1
    have hxin : (⟨t, ht⟩ : Fin 11) ∈ x := by
      have h := tbit_mskF_fin x ⟨t, ht⟩; simp only at h; rw [hxt] at h; simpa using h.symm
    have hin := htie ⟨t - 1, by omega⟩ hw hpre (hfe ▸ hxin)
    have hx1 : (mskF x).testBit (t - 1) = true := by
      have h := tbit_mskF_fin x ⟨t - 1, by omega⟩; simp only at h; rw [h]; simpa using hin
    rcases ht0 with h | h
    · omega
    · rw [hx1] at h; exact absurd h (by simp)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
