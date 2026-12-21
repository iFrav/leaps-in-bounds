module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsK

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem pc11_cnt11_all : (List.range 2048).all (fun v => pc11 v == cnt11 v) = true := by decide +kernel

theorem pc11_eq {v : Nat} (hv : v < 2048) : pc11 v = cnt11 v := by
  have := List.all_eq_true.1 pc11_cnt11_all v (List.mem_range.2 hv); simpa using this

theorem popT_mkDat {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap v : Nat}
    (hv : v < 2048) : popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) v = cnt11 v := by
  show (cPOPT >>> (4 * v)) &&& 15 = _
  rw [cPOPT_get hv, pc11_eq hv]

theorem cnt11_lt16 (v : Nat) : cnt11 v < 16 := by have := cnt11_le v; omega

theorem row_of_XP {u : Nat → Bool} {X : Nat → Nat} {XP i : Nat} (h : XPOK u X XP) (hi : i < 10) (hu : u i = false)
    (hX : X i < 2048) : (XP >>> (11 * i)) &&& 2047 = X i := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (2047 : Nat) = 2 ^ 11 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one, h]
  by_cases ht : t < 11
  · have e1 : (11 * i + t) / 11 = i := by omega
    have e2 : (11 * i + t) % 11 = t := by omega
    have e3 : 11 * i + t < 110 := by omega
    simp [e1, e2, e3, hu, ht]
  · have : X i < 2 ^ t := lt_of_lt_of_le hX
      (le_trans (by norm_num : (2048 : Nat) ≤ 2 ^ 11) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [ht, Nat.testBit_lt_two_pow this]

def INB (u : Nat → Bool) (X : Nat → Nat) (IN : Nat) : Prop :=
  ∀ a b t, a < b → b < 10 → t < 4 →
    IN.testBit (4 * (10 * a + b) + t) = (!u a && !u b && (cnt11 (X a &&& X b)).testBit t)

theorem INB_get {u : Nat → Bool} {X : Nat → Nat} {IN a b : Nat} (h : INB u X IN) (hab : a < b) (hb : b < 10)
    (ha : u a = false) (hb' : u b = false) : (IN >>> (4 * (10 * a + b))) &&& 15 = cnt11 (X a &&& X b) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (15 : Nat) = 2 ^ 4 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 4
  · rw [h a b t hab hb ht, ha, hb']; simp [ht]
  · have : cnt11 (X a &&& X b) < 2 ^ t := lt_of_lt_of_le (cnt11_lt16 _)
      (le_trans (by norm_num : (16 : Nat) ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [ht, Nat.testBit_lt_two_pow this]

def slot (i r : Nat) : Nat := bif Nat.blt i r then 10 * i + r else 10 * r + i

theorem inUpd_zero (d : Dat) (XP Pm r x i a : Nat) : inUpd d XP Pm r x 0 i a = a := rfl

theorem inUpd_succ (d : Dat) (XP Pm r x k i a : Nat) : inUpd d XP Pm r x (k + 1) i a =
    inUpd d XP Pm r x k (i + 1) (bif bit Pm i then
      a ||| (popT d (((XP >>> (11 * i)) &&& 2047) &&& x) <<< (4 * slot i r)) else a) := rfl

theorem inUpd_testBit (d : Dat) (XP Pm r x : Nat) :
    ∀ k i a p, (inUpd d XP Pm r x k i a).testBit p = true ↔
      a.testBit p = true ∨ ∃ i', i ≤ i' ∧ i' < i + k ∧ Pm.testBit i' = true ∧
        (popT d (((XP >>> (11 * i')) &&& 2047) &&& x) <<< (4 * slot i' r)).testBit p = true := by
  intro k
  induction k with
  | zero => intro i a p; rw [inUpd_zero]; constructor
            · exact Or.inl
            · rintro (h | ⟨i', h1, h2, _⟩)
              · exact h
              · omega
  | succ k ih =>
    intro i a p
    rw [inUpd_succ, ih, bit_eq]
    cases hP : Pm.testBit i
    · simp only [Bool.cond_false]
      constructor
      · rintro (h | ⟨i', h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i', by omega, by omega, h3, h4⟩
      · rintro (h | ⟨i', h1, h2, h3, h4⟩)
        · exact Or.inl h
        · by_cases hii : i' = i
          · subst hii; rw [hP] at h3; exact absurd h3 (by simp)
          · exact Or.inr ⟨i', by omega, by omega, h3, h4⟩
    · simp only [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | ⟨i', h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, le_refl _, by omega, hP, h⟩
        · exact Or.inr ⟨i', by omega, by omega, h3, h4⟩
      · rintro (h | ⟨i', h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hii : i' = i
          · subst hii; exact Or.inl (Or.inr h4)
          · exact Or.inr ⟨i', by omega, by omega, h3, h4⟩

theorem shl_slot_testBit {v s' a b t : Nat} (hv : v < 16) (ht : t < 4) :
    (v <<< (4 * s')).testBit (4 * (10 * a + b) + t) = (decide (s' = 10 * a + b) && v.testBit t) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hs : s' = 10 * a + b
  · subst hs; simp
  · simp only [hs, decide_false, Bool.false_and]
    by_cases hle : 4 * s' ≤ 4 * (10 * a + b) + t
    · have : 4 ≤ 4 * (10 * a + b) + t - 4 * s' := by omega
      have hb : v.testBit (4 * (10 * a + b) + t - 4 * s') = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hv (le_trans (by norm_num : (16 : Nat) ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) this)))
      simp [hle, hb]
    · simp [hle]

theorem slot_eq {i r a b : Nat} (hi : i < 10) (hr : r < 10) (hab : a < b) (hb : b < 10) (_hir : i ≠ r) :
    slot i r = 10 * a + b ↔ (i = a ∧ r = b) ∨ (r = a ∧ i = b) := by
  unfold slot
  cases h : Nat.blt i r
  · have : ¬ i < r := by
      intro hlt; have := Nat.blt_eq.mpr hlt; rw [h] at this; exact absurd this (by simp)
    simp only [Bool.cond_false]; omega
  · have : i < r := Nat.blt_eq.mp h
    simp only [Bool.cond_true]; omega

theorem INB_step {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {u : Nat → Bool} {X : Nat → Nat} {IN XP Pm r x : Nat} (hIN : INB u X IN) (hXP : XPOK u X XP)
    (hPm : PmOK u Pm) (hr : r < 10) (hu : u r = true) (hx : x < 2048) (hX : ∀ i, X i < 2048) :
    INB (uAfter u r) (xAfter X r x) (inUpd (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) XP Pm r x 10 0 IN) := by
  intro a b t hab hb ht
  apply Bool.eq_iff_iff.mpr
  rw [inUpd_testBit]

  have hcon : ∀ i', i' < 10 → Pm.testBit i' = true →
      (popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) (((XP >>> (11 * i')) &&& 2047) &&& x) <<<
        (4 * slot i' r)).testBit (4 * (10 * a + b) + t) =
      (decide (slot i' r = 10 * a + b) && (cnt11 (X i' &&& x)).testBit t) := by
    intro i' hi' hP
    have hu' : u i' = false := by rw [hPm] at hP; simpa [hi'] using hP
    rw [row_of_XP hXP hi' hu' (hX i'),
      popT_mkDat (lt_of_le_of_lt Nat.and_le_right hx)]
    exact shl_slot_testBit (cnt11_lt16 _) ht
  have hold := hIN a b t hab hb ht
  have uA : ∀ j, uAfter u r j = false ↔ (j = r ∨ u j = false) := by
    intro j; simp only [uAfter]; by_cases hj : j = r <;> simp [hj]
  have xA : ∀ j, xAfter X r x j = if j = r then x else X j := fun j => rfl
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', uA, uA, xA, xA]
  constructor
  · rintro (h | ⟨i', _, h2, h3, h4⟩)
    · rw [hold, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have har : a ≠ r := by rintro rfl; rw [hu] at h1; exact absurd h1 (by simp)
      have hbr : b ≠ r := by rintro rfl; rw [hu] at h2; exact absurd h2 (by simp)
      rw [ite_eq_right har, ite_eq_right hbr]
      exact ⟨⟨Or.inr h1, Or.inr h2⟩, h3⟩
    · rw [hcon i' (by omega) h3] at h4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      have hu' : u i' = false := by rw [hPm] at h3; simpa [show i' < 10 by omega] using h3
      have hir : i' ≠ r := by rintro rfl; rw [hu] at hu'; exact absurd hu' (by simp)
      rcases (slot_eq (by omega) hr hab hb hir).1 h4.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_right hir, ite_eq_left rfl]; exact ⟨⟨Or.inr hu', Or.inl rfl⟩, h4.2⟩
      · rw [ite_eq_left rfl, ite_eq_right hir, Nat.land_comm]; exact ⟨⟨Or.inl rfl, Or.inr hu'⟩, h4.2⟩
  · rintro ⟨⟨hua, hub⟩, hbit⟩
    by_cases har : a = r
    · subst har
      have hbr : b ≠ a := by omega
      have hub' : u b = false := hub.resolve_left hbr
      rw [ite_eq_left rfl, ite_eq_right hbr, Nat.land_comm] at hbit
      have hP : Pm.testBit b = true := by rw [hPm]; simp [hb, hub']
      refine Or.inr ⟨b, by omega, by omega, hP, ?_⟩
      rw [hcon b hb hP, (slot_eq hb hr hab hb hbr).2 (Or.inr ⟨rfl, rfl⟩)]
      simp [hbit]
    · by_cases hbr : b = r
      · subst hbr
        have hua' : u a = false := hua.resolve_left har
        rw [ite_eq_right har, ite_eq_left rfl] at hbit
        have hP : Pm.testBit a = true := by rw [hPm]; simp [show a < 10 by omega, hua']
        refine Or.inr ⟨a, by omega, by omega, hP, ?_⟩
        rw [hcon a (by omega) hP, (slot_eq (by omega) hr hab hb har).2 (Or.inl ⟨rfl, rfl⟩)]
        simp [hbit]
      · left
        rw [ite_eq_right har, ite_eq_right hbr] at hbit
        rw [hold, hua.resolve_left har, hub.resolve_left hbr, hbit]; rfl

def COK (u : Nat → Bool) (X : Nat → Nat) (C : Nat) : Prop :=
  ∀ p, C.testBit p = (decide (p < 110 ∧ p % 10 < 10) && !u (p % 10) && (X (p % 10)).testBit (p / 10))

theorem spread_testBit : ∀ n x p, (spread n x).testBit p = (decide (p % 10 = 0 ∧ p / 10 < n) && x.testBit (p / 10)) := by
  intro n
  induction n with
  | zero => intro x p; simp [spread]
  | succ n ih =>
    intro x p
    simp only [spread, land_eq, lor_eq, shl_eq', shiftRight_eq']
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, ih, Nat.testBit_shiftRight]
    by_cases hp : p < 10
    · have h10 : ¬ 10 ≤ p := by omega
      by_cases h0 : p = 0
      · subst h0; simp
      · have : (1 : Nat).testBit p = false := by
          rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; simp; omega
        simp [this, h10]; omega
    · have h1 : (1 : Nat).testBit p = false := by
        rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; simp; omega
      have e1 : (p - 10) % 10 = p % 10 := by omega
      have e2 : (p - 10) / 10 + 1 = p / 10 := by omega
      simp only [h1, Bool.and_false, Bool.false_or, show 10 ≤ p by omega, decide_true, Bool.true_and, e1]
      rw [Nat.add_comm 1, e2]
      congr 1
      simp only [decide_eq_decide]; omega

theorem COK_step {u : Nat → Bool} {X : Nat → Nat} {C r x : Nat} (hC : COK u X C) (hr : r < 10) (hu : u r = true)
    (hx : x < 2048) :
    COK (uAfter u r) (xAfter X r x) (C ||| (spread 11 x <<< r)) := by
  intro p
  rw [Nat.testBit_or, hC, Nat.testBit_shiftLeft, spread_testBit]
  simp only [uAfter, xAfter]
  by_cases hpr : p % 10 = r
  · have hle : r ≤ p := by omega
    have e1 : (p - r) % 10 = 0 := by omega
    have e2 : (p - r) / 10 = p / 10 := by omega
    simp only [hpr, hu, hle, e1, e2, beq_self_eq_true, Bool.not_true, Bool.and_false,
      decide_true, Bool.true_and, ite_true]
    by_cases h11 : p / 10 < 11
    · have : p < 110 := by omega
      simp [h11, this, hr]
    · have : ¬ p < 110 := by omega
      have hb : x.testBit (p / 10) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (le_trans (by norm_num : (2048 : Nat) ≤ 2 ^ 11) (Nat.pow_le_pow_right (by norm_num)
          (by omega))))
      simp [h11, this, hb]
  · have : (p % 10 == r) = false := by simp [hpr]
    simp only [this, hpr, ite_false, Bool.not_false, Bool.and_true]
    have hz : (decide (r ≤ p) && (decide ((p - r) % 10 = 0 ∧ (p - r) / 10 < 11) && x.testBit ((p - r) / 10))) =
        false := by
      by_cases hle : r ≤ p
      · have : ¬ (p - r) % 10 = 0 := by omega
        simp [hle, this]
      · simp [hle]
    rw [hz, Bool.or_false]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
