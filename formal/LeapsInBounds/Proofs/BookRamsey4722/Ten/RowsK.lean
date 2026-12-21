module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsDom

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def BrkOK (u : Nat → Bool) (X : Nat → Nat) (brk : Nat) : Prop :=
  brk.testBit 0 = true ∧ ∀ t, 1 ≤ t → t < 11 → brk.testBit t = false →
    ∀ i < 10, u i = false → (X i).testBit (t - 1) = (X i).testBit t

theorem BrkOK_step {u : Nat → Bool} {X : Nat → Nat} {brk r x : Nat} (hB : BrkOK u X brk) :
    BrkOK (uAfter u r) (xAfter X r x) (brk ||| ((x ^^^ (x <<< 1)) &&& 2047)) := by
  constructor
  · rw [Nat.testBit_or, hB.1]; rfl
  · intro t h1 h2 hb i hi hui
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at hb
    have h2047 : (2047 : Nat).testBit t = true := by
      rw [show (2047 : Nat) = 2 ^ 11 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp [h2]
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, h2047] at hb
    have hx : x.testBit t = x.testBit (t - 1) := by
      have := hb.2; simp only [Bool.and_true] at this
      have h1' : decide (1 ≤ t) = true := by simp [h1]
      rw [h1', Bool.true_and] at this
      cases h : x.testBit t <;> cases h' : x.testBit (t - 1) <;> simp_all
    by_cases hir : i = r
    · simp only [xAfter, hir, ite_true]; exact hx.symm
    · have hu : u i = false := by
        simp only [uAfter] at hui; cases h : u i
        · rfl
        · simp [h, hir] at hui
      simp only [xAfter, hir, ite_false]
      exact hB.2 t h1 h2 hb.1 i hi hu

theorem shl_eq' (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

set_option exponentiation.threshold 30000 in
theorem p1024 : (2 : Nat) ^ 1024 < 2 ^ 1025 := Nat.pow_lt_pow_right (by omega) (by omega)

set_option exponentiation.threshold 30000 in
theorem p1024' : (2 : Nat) ^ 1024 - 1 < 2 ^ 1024 := Nat.sub_lt (Nat.two_pow_pos _) (by omega)

theorem pk_cons (k n : Nat) (c : Nat → Nat) : pk k (n + 1) c = c 0 + 2 ^ k * pk k n (fun w => c (w + 1)) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk, ih, pk]
    have : 2 ^ (k * (n + 1)) = 2 ^ k * 2 ^ (k * n) := by rw [← Nat.pow_add]; ring_nf
    rw [this]; ring

set_option exponentiation.threshold 30000 in
theorem spreadK_eq {ones : Nat} (ho : ones < 2 ^ 1025) :
    ∀ n x, spreadK n ones x = pk 1025 n (fun w => if x.testBit w then ones else 0) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [spreadK, lor_eq, shl_eq', shiftRight_eq', ih, pk_cons, bit_eq]
    have hlt : (bif x.testBit 0 then ones else 0) < 2 ^ 1025 := by cases x.testBit 0 <;> simp [-Nat.reducePow, ho]
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]
    congr 1
    · cases x.testBit 0 <;> rfl
    · congr 1; apply pk_congr; intro w _; rw [Nat.testBit_shiftRight, Nat.add_comm]

theorem cPS10_all_lt : cPS10.all (fun P => decide (P < 2 ^ 1024)) = true := by decide +kernel

theorem cPS10_getL_lt {r : Nat} (hr : r < 10) : getL cPS10 r < 2 ^ 1024 := by
  interval_cases r <;> decide +kernel

theorem cONESK_pk : cONESK = pk 1025 11 (fun _ => 2 ^ 1024 - 1) := by
  rw [cONESK_eq, blk_eq_pk (k := 1025) (by have := p1024'; have := p1024; omega)]

theorem cGK_pk : cGK = pk 1025 11 (fun _ => 2 ^ 1024) := by decide +kernel

theorem repK_pk {v : Nat} (hv : v < 2 ^ 1025) : repK v = pk 1025 11 (fun _ => v) := by
  rw [show repK v = blk 11 (fun w => 1025 * w) v from rfl, blk_eq_pk hv]

theorem colWords_mkDat {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap r : Nat}
    (hr : r < 10) : ColWords (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) r (getL cPS10 r) := by
  have hb := cPS10_getL_lt hr
  have hb' : getL cPS10 r < 2 ^ 1025 := by have := p1024; omega
  refine ⟨hb, cONESK_pk, cGK_pk, ?_, ?_⟩
  · rw [rmAt_mkDat hr]; exact repK_pk hb'
  · rw [rmAt_mkDat hr]
    show cONESK ^^^ repK (getL cPS10 r) = _
    rw [cONESK_pk, repK_pk hb', pk_xor (by omega) (fun _ _ => by have := p1024'; have := p1024; omega)
      (fun _ _ => hb')]

def KOK (okm : Nat) (u : Nat → Bool) (X : Nat → Nat) (K : Nat) : Prop :=
  ∃ kc : Nat → Nat, K = pk 1025 11 kc ∧ (∀ w < 11, kc w < 2 ^ 1024) ∧
    ∀ w < 11, ∀ m < 1024, okm.testBit m = true → (∀ i < 10, u i = false → m.testBit i = (X i).testBit w) →
      (kc w).testBit m = true

set_option exponentiation.threshold 30000 in
theorem KOK_step {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {okm : Nat} {u : Nat → Bool} {X : Nat → Nat} {K r x : Nat} (hK : KOK okm u X K) (hr : r < 10)
    (hu : u r = true) :
    KOK okm (uAfter u r) (xAfter X r x)
      ((K &&& (rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).B1 &&&
          spreadK 11 (cONESK &&& ((1 <<< 1024) - 1)) x) |||
        (K &&& (rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).B0 &&&
          (cONESK ^^^ spreadK 11 (cONESK &&& ((1 <<< 1024) - 1)) x))) := by
  obtain ⟨kc, hK, hkc, hgood⟩ := hK
  have cw := colWords_mkDat (adj := adj) (deg := deg) (LO := LO) (HI := HI) (ok8 := ok8) (ok9 := ok9)
    (ok10 := ok10) (auts := auts) (cap := cap) hr
  set b := getL cPS10 r
  have hones : cONESK &&& ((1 <<< 1024) - 1) = 2 ^ 1024 - 1 := by decide +kernel
  have hall' : (2 : Nat) ^ 1024 - 1 < 2 ^ 1024 := p1024'
  have hall : (2 : Nat) ^ 1024 - 1 < 2 ^ 1025 := by have := p1024; omega
  rw [hones, spreadK_eq hall, cw.b1, cw.b0, hK, cONESK_pk]
  have hxb : ∀ w < 11, (if x.testBit w then 2 ^ 1024 - 1 else 0 : Nat) < 2 ^ 1025 := by
    intro w _; split
    · exact hall
    · positivity
  have hk' : ∀ w < 11, kc w < 2 ^ 1025 := fun w hw => by have := hkc w hw; omega
  have hb' : ∀ w < 11, (fun _ => b) w < 2 ^ 1025 := fun _ _ => by
    show b < 2 ^ 1025; have := cw.hb; omega
  have hnb : (2 ^ 1024 - 1) ^^^ b < 2 ^ 1024 := Nat.xor_lt_two_pow hall' cw.hb
  have hand : ∀ a c : Nat, a < 2 ^ 1025 → a &&& c < 2 ^ 1025 := fun a c ha => lt_of_le_of_lt Nat.and_le_left ha
  rw [pk_and (by omega) hk' hb', pk_and (by omega) (fun w hw => hand _ _ (hk' w hw)) hxb,
    pk_xor (by omega) (fun _ _ => hall) hxb,
    pk_and (by omega) hk' (fun _ _ => by show (2 ^ 1024 - 1) ^^^ b < 2 ^ 1025; omega),
    pk_and (by omega) (fun w hw => hand _ _ (hk' w hw)) (fun w hw => Nat.xor_lt_two_pow hall (hxb w hw)),
    pk_or (by omega) (fun w hw => hand _ _ (hand _ _ (hk' w hw)))
      (fun w hw => hand _ _ (hand _ _ (hk' w hw)))]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro w hw
    have := hkc w hw
    exact Nat.or_lt_two_pow (lt_of_le_of_lt (le_trans Nat.and_le_left Nat.and_le_left) this)
      (lt_of_le_of_lt (le_trans Nat.and_le_left Nat.and_le_left) this)
  · intro w hw m hm hok hagree
    have hold := hgood w hw m hm hok (fun i hi hui => by
      have hir : i ≠ r := by rintro rfl; rw [hu] at hui; exact absurd hui (by simp [-Nat.reducePow])
      have hu' : uAfter u r i = false := by simp [-Nat.reducePow, uAfter, hui]
      have := hagree i hi hu'
      simpa [-Nat.reducePow, xAfter, hir] using this)
    have hmr : m.testBit r = x.testBit w := by
      have := hagree r hr (by simp [-Nat.reducePow, uAfter]); simpa [-Nat.reducePow, xAfter] using this
    have hbm : b.testBit m = m.testBit r := cPS10_testBit hr hm
    have hall_m : (2 ^ 1024 - 1 : Nat).testBit m = true := by rw [Nat.testBit_two_pow_sub_one]; simp [-Nat.reducePow, hm]
    cases hxw : x.testBit w <;>
      simp [-Nat.reducePow, Nat.testBit_and, Nat.testBit_xor, hold, hbm, hall_m, hmr, hxw, hm]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
