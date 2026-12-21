module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsClose
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.StarMain
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsTop

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

theorem rowCut_bit_inv (d : Dat) (t colw y : ℕ) : ∀ (Xs : List ℕ) (i acc : ℕ),
    (rowCut d t colw i (Xs.map (cnt d)) (Xs.map fun x => cnt d (d.FULL ^^^ x)) acc).testBit y = true →
    acc.testBit y = true ∧ ∀ k < Xs.length, (rcut d t colw (i + k) (Xs.getD k 0)).testBit y = true
  | [], i, acc, h => by simp [rowCut] at h; exact ⟨h, fun k hk => by simp at hk⟩
  | x :: Xs, i, acc, h => by
    have h0 : Nat.beq acc 0 = false := by
      cases e : Nat.beq acc 0
      · rfl
      · simp only [List.map_cons, rowCut, e, Bool.cond_true] at h; simp at h
    simp only [List.map_cons, rowCut, h0, Bool.cond_false, Tabs.nland] at h
    obtain ⟨h1, h2⟩ := rowCut_bit_inv d t colw y Xs (i + 1) _ h
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun k hk => ?_⟩
    rcases k with _ | k
    · simpa [rcut] using h1.2
    · have := h2 k (by simp at hk; omega)
      rw [show i + 1 + k = i + (k + 1) by omega] at this
      simpa using this

theorem rowCut_sub (d : Dat) (t colw y : ℕ) (Xs : List ℕ) (i acc : ℕ)
    (h : (rowCut d t colw i (Xs.map (cnt d)) (Xs.map fun x => cnt d (d.FULL ^^^ x)) acc).testBit y = true) :
    acc.testBit y = true := (rowCut_bit_inv d t colw y Xs i acc h).1

set_option exponentiation.threshold 30000 in
theorem okf_bit {ok8 ok9 ok10 f m : Nat} (hok : ok8 < 2 ^ 1024 ∧ ok9 < 2 ^ 1024 ∧ ok10 < 2 ^ 1024)
    (hf : f = 8 ∨ f = 9 ∨ f = 10) (hm : m < 1024) :
    (ok8 ||| (ok9 <<< 1024) ||| (ok10 <<< 2048)).testBit (1024 * (f - 8) + m) = (Tabs.okOf ok8 ok9 ok10 f).testBit m := by
  obtain ⟨h8, h9, h10⟩ := hok
  have z : ∀ v : Nat, v < 2 ^ 1024 → ∀ p, 1024 ≤ p → v.testBit p = false := fun v hv p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hp))
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases hf with rfl | rfl | rfl
  · simp [Tabs.okOf, show ¬ 1024 ≤ m by omega, show ¬ 2048 ≤ m by omega]
  · rw [show 1024 * (9 - 8) + m = 1024 + m by omega, z ok8 h8 _ (by omega)]
    simp [Tabs.okOf, show ¬ 2048 ≤ 1024 + m by omega]
  · rw [show 1024 * (10 - 8) + m = 2048 + m by omega, z ok8 h8 _ (by omega)]
    simp [Tabs.okOf, z ok9 h9 (1024 + m) (by omega), show 2048 + m - 1024 = 1024 + m by omega]

theorem nble_f (a b : ℕ) : Nat.ble a b = false ↔ ¬ a ≤ b := by rw [← Bool.not_eq_true, Nat.ble_eq]

variable {adj deg : List ℕ} {LO HI ok8 ok9 ok10 : ℕ} {auts : List (List ℕ)} {cap : ℕ} {sx sn : List (ℕ × ℕ)}

theorem baseF_bit (hok : ok8 < 2 ^ 1024 ∧ ok9 < 2 ^ 1024 ∧ ok10 < 2 ^ 1024) (M : Finset (Fin 10))
    (Y : Finset (Fin 11)) {f : ℕ} (hf : f = 8 ∨ f = 9 ∨ f = 10) :
    (baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) f).testBit (mskF Y) = true ↔
      (M.card + Y.card = f ∧ 4 ≤ Y.card ∧ (Tabs.okOf ok8 ok9 ok10 f).testBit (Tabs.enc M) = true) := by
  have hy : mskF Y < 2048 := by have := mskF_lt Y; simpa using this
  have hU : cU.testBit (mskF Y) = true := by rw [cU_testBit]; simpa using hy
  have hYc : pv cPC (mskF Y) = Y.card := by rw [cPC_pv hy, pc11_eq hy, cnt11_mskF]
  show (bif Nat.ble M.card f && Nat.ble (4 + M.card) f && Nat.ble (f - M.card) 10 &&
      bit (ok8 ||| (ok9 <<< 1024) ||| (ok10 <<< 2048)) (1024 * (f - 8) + Tabs.enc M)
    then rng cU cPC (f - M.card) (f - M.card) else 0).testBit (mskF Y) = true ↔ _
  rw [bit_eq, okf_bit hok hf (Tabs.enc_lt M)]
  cases hc : (Nat.ble M.card f && Nat.ble (4 + M.card) f && Nat.ble (f - M.card) 10 &&
      (Tabs.okOf ok8 ok9 ok10 f).testBit (Tabs.enc M))
  · simp only [Bool.cond_false, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro e h4 hk
    simp only [Bool.and_eq_false_iff, nble_f] at hc
    rcases hc with ((h | h) | h) | h
    · omega
    · omega
    · omega
    · rw [hk] at h; exact absurd h (by simp)
  · simp only [Bool.cond_true]
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    rw [testBit_rng _ _ _ _ _ hU, hYc]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨by omega, by omega, hc.2⟩
    · intro h; omega

theorem base_bit (hok : ok8 < 2 ^ 1024 ∧ ok9 < 2 ^ 1024 ∧ ok10 < 2 ^ 1024) (M : Finset (Fin 10))
    (Y : Finset (Fin 11)) :
    (baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 8 |||
      baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 9 |||
      baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 10).testBit (mskF Y) = true ↔
      (8 ≤ M.card + Y.card ∧ M.card + Y.card ≤ 10 ∧ 4 ≤ Y.card ∧
        (Tabs.okOf ok8 ok9 ok10 (M.card + Y.card)).testBit (Tabs.enc M) = true) := by
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [baseF_bit hok M Y (Or.inl rfl), baseF_bit hok M Y (Or.inr (Or.inl rfl)), baseF_bit hok M Y (Or.inr (Or.inr rfl))]
  constructor
  · rintro ((⟨e, h4, hk⟩ | ⟨e, h4, hk⟩) | ⟨e, h4, hk⟩) <;> rw [e] <;> exact ⟨by omega, by omega, h4, hk⟩
  · rintro ⟨h8, h10, h4, hk⟩
    have : M.card + Y.card = 8 ∨ M.card + Y.card = 9 ∨ M.card + Y.card = 10 := by omega
    rcases this with e | e | e <;> rw [e] at hk
    · exact Or.inl (Or.inl ⟨e, h4, hk⟩)
    · exact Or.inl (Or.inr ⟨e, h4, hk⟩)
    · exact Or.inr ⟨e, h4, hk⟩

theorem rcut_bit {I : Inst}
    (hadj : ∀ i : Fin 10, (packL 10 adj >>> (10 * i.val)) &&& 1023 = Tabs.enc (I.H i))
    (hdeg : ∀ i : Fin 10, (packL 4 deg >>> (4 * i.val)) &&& 15 = I.d i)
    (M : Finset (Fin 10)) (X Y : Finset (Fin 11)) (i : Fin 10) :
    (rcut (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) i (mskF X)).testBit (mskF Y) = true ↔
      (if i ∈ M then ((Y ∩ X).card : ℤ) + (M ∩ I.H i).card ≤ 3
       else ((Y \ X).card : ℤ) ≥ 14 - I.d i - M.card + (M ∩ I.H i).card) := by
  have hy : mskF Y < 2048 := by have := mskF_lt Y; simpa using this
  have hU : cU.testBit (mskF Y) = true := by rw [cU_testBit]; simpa using hy
  have hp : popT (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) (Tabs.enc M &&& Tabs.enc (I.H i)) =
      (M ∩ I.H i).card := by rw [enc_inter]; exact Tabs.pc_enc _
  have hbit : bit (Tabs.enc M) i = decide (i ∈ M) := by rw [bit_eq]; exact Tabs.testBit_enc_fin M i
  show (bif bit (Tabs.enc M) i.val then
      (bif Nat.ble (popT (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn)
          (Tabs.enc M &&& ((packL 10 adj >>> (10 * i.val)) &&& 1023))) 3 then
        rng cU (cntL cPS (mskF X) ⟨0, 0, 0, 0⟩) 0
          (3 - popT (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) (Tabs.enc M &&& ((packL 10 adj >>> (10 * i.val)) &&& 1023)))
        else 0)
      else ge cU (cntL cPS (2047 ^^^ mskF X) ⟨0, 0, 0, 0⟩)
        (14 + popT (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) (Tabs.enc M &&& ((packL 10 adj >>> (10 * i.val)) &&& 1023)) -
          ((packL 4 deg >>> (4 * i.val)) &&& 15) - M.card)).testBit (mskF Y) = true ↔ _
  rw [hadj i, hdeg i, hp, hbit]
  by_cases hm : i ∈ M
  · rw [ite_eq_left hm, decide_eq_true hm, Bool.cond_true]
    cases hc : Nat.ble (M ∩ I.H i).card 3
    · simp only [Bool.cond_false, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_le]
      have := (nble_f _ _).1 hc; omega
    · rw [Bool.cond_true, testBit_rng _ _ _ _ _ hU, pv_cnt_PS hy, Nat.land_comm, cnt11_inter]
      have := Nat.ble_eq ▸ hc
      simp only [decide_eq_true_eq]
      constructor
      · intro h; omega
      · intro h; omega
  · rw [ite_eq_right hm, decide_eq_false hm, Bool.cond_false, testBit_ge _ _ _ _ hU, pv_cnt_PS hy, xor_mskF,
      cnt11_inter, sdiff_card]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; omega
    · intro h; omega

theorem colw_enc {LO HI okm : ℕ} {c : ℕ → ℕ} {st : St} {s : State} (hE : EncB LO HI okm c st s)
    (hP : s.P = univ) (w : Fin 11) : (st.C >>> (10 * w.val)) &&& 1023 = Tabs.enc (s.col w) := by
  obtain ⟨-, -, -, -, -, -, -, -, hC⟩ := hE
  have hall : ∀ i : Fin 10, i ∈ s.P := fun i => by rw [hP]; exact Finset.mem_univ i
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (1023 : ℕ) = 2 ^ 10 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one, Tabs.testBit_enc]
  by_cases ht : t < 10
  · rw [hC]
    have e1 : (10 * w.val + t) % 10 = t := by omega
    have e2 : (10 * w.val + t) / 10 = w.val := by omega
    have e3 : 10 * w.val + t < 110 := by have := w.isLt; omega
    rw [e1, e2, uOf_fin s ⟨t, ht⟩, testBit_xOf s ⟨t, ht⟩ w]
    simp [ht, hall, State.col, e3]
  · simp [ht]

theorem getL_mem : ∀ (l : List ℕ) (k : ℕ), k < l.length → getL l k ∈ l
  | [], _, h => by simp at h
  | a :: _, 0, _ => by simp [getL]
  | _ :: l, k + 1, h => List.mem_cons_of_mem _ (getL_mem l k (by simp at h; omega))

set_option exponentiation.threshold 30000 in

theorem d0of_lt (C : ℕ) (Xs : List ℕ) (w : ℕ) (hw : w < 11) :
    d0of (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) C (Xs.map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) x)
      (Xs.map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) ((mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).FULL ^^^ x))
      w < 2 ^ 2048 := by
  apply Nat.lt_pow_two_of_testBit; intro y hy
  cases h : (d0of (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) C
      (Xs.map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) x)
      (Xs.map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) ((mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).FULL ^^^ x))
      w).testBit y
  · rfl
  · exfalso
    have hs := rowCut_sub _ _ _ y Xs 0 _ h
    simp only [land_eq, lor_eq, xor_eq, shiftRight_eq', Nat.mul_eq,
      show (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).U = cU from rfl,
      show (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).PS = cPS from rfl] at hs
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor] at hs
    have hP : getL cPS w < 2 ^ 2048 := cPS_lt (getL_mem _ _ (by rw [cPS_length]; exact hw))
    have h1 : cU.testBit y = false := by rw [cU_testBit]; simp; omega
    have h2 : (getL cPS w).testBit y = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hP (Nat.pow_le_pow_right (by omega) hy))
    have := hs.2
    rw [h1, h2] at this; exact absurd this (by simp)

theorem d0of_mem {I : Inst}
    (hadj : ∀ i : Fin 10, (packL 10 adj >>> (10 * i.val)) &&& 1023 = Tabs.enc (I.H i))
    (hdeg : ∀ i : Fin 10, (packL 4 deg >>> (4 * i.val)) &&& 15 = I.d i)
    (hok : ok8 < 2 ^ 1024 ∧ ok9 < 2 ^ 1024 ∧ ok10 < 2 ^ 1024)
    {okm : ℕ} {c : ℕ → ℕ} {st : St} {s : State} (hE : EncB LO HI okm c st s) (hP : s.P = univ)
    (w : Fin 11) (Y : Finset (Fin 11)) :
    (d0of (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) st.C
      ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) x)
      ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn)
        ((mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).FULL ^^^ x)) w).testBit (mskF Y) = true ↔
      Y ∈ D0 I (Tabs.tabOf LO HI ok8 ok9 ok10) s w := by
  have hXP := hE.2.2.2.1
  have hall : ∀ i : Fin 10, i ∈ s.P := fun i => by rw [hP]; exact Finset.mem_univ i
  have hcol := colw_enc hE hP w
  set M := s.col w with hMdef
  have hpopc : popT (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) (Tabs.enc M) = M.card := Tabs.pc_enc M
  have hy : mskF Y < 2048 := by have := mskF_lt Y; simpa using this
  have hU : cU.testBit (mskF Y) = true := by rw [cU_testBit]; simpa using hy
  have hrowX : ∀ k (hk : k < 10), (rowsOf 10 st.XP).getD k 0 = mskF (s.X ⟨k, hk⟩) := by
    intro k hk
    rw [rowsOf_getD 10 st.XP k hk, row_of_XP hXP hk (by rw [uOf_fin s ⟨k, hk⟩]; simp [hall]) (xOf_lt s k),
      xOf_fin s ⟨k, hk⟩]
  have hd0 : d0of (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) st.C
      ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) x)
      ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn)
        ((mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).FULL ^^^ x)) w =
      rowCut (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 0
        ((rowsOf 10 st.XP).map (cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn)))
        ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn)
          ((mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).FULL ^^^ x))
        ((baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 8 |||
          baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 9 |||
          baseF (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) M.card (Tabs.enc M) 10) &&& (cU ^^^ getL cPS w)) := by
    simp only [d0of, land_eq, lor_eq, xor_eq, shiftRight_eq', Nat.mul_eq,
      show (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).U = cU from rfl,
      show (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).PS = cPS from rfl]
    rw [hcol, hpopc]
  rw [hd0]
  have hokm : M ∈ (Tabs.tabOf LO HI ok8 ok9 ok10).okmf (M.card + Y.card) ↔
      (Tabs.okOf ok8 ok9 ok10 (M.card + Y.card)).testBit (Tabs.enc M) = true := by simp [Tabs.tabOf]
  simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hokm]
  constructor
  · intro h
    obtain ⟨hacc, hrows⟩ := rowCut_bit_inv _ _ _ _ (rowsOf 10 st.XP) 0 _ h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, hU, cPS_testBit w.isLt hy,
      show (mskF Y).testBit w.val = (mskF Y).testBit ↑w from rfl, testBit_mskF_fin Y w] at hacc
    obtain ⟨hb, hwY⟩ := hacc
    rw [base_bit hok] at hb
    refine ⟨by simpa using hwY, hb.2.2.1, hb.1, hb.2.1, hb.2.2.2, fun i => ?_⟩
    have := hrows i (by rw [rowsOf_length]; exact i.isLt)
    rw [Nat.zero_add, hrowX i i.isLt] at this
    exact (rcut_bit hadj hdeg M _ Y i).1 this
  · rintro ⟨hwY, h4, h8, h10, hk, hrow⟩
    apply rowCut_bit _ _ _ _ (rowsOf 10 st.XP) 0 _
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, hU, cPS_testBit w.isLt hy,
        show (mskF Y).testBit w.val = (mskF Y).testBit ↑w from rfl, testBit_mskF_fin Y w, base_bit hok]
      exact ⟨⟨h8, h10, h4, hk⟩, by simp [hwY]⟩
    · intro k hk
      rw [rowsOf_length] at hk
      rw [Nat.zero_add, hrowX k hk]
      exact (rcut_bit hadj hdeg M _ Y ⟨k, hk⟩).2 (hrow ⟨k, hk⟩)

theorem star_mkDat {I : Inst}
    (hadj : ∀ i : Fin 10, (packL 10 adj >>> (10 * i.val)) &&& 1023 = Tabs.enc (I.H i))
    (hdeg : ∀ i : Fin 10, (packL 4 deg >>> (4 * i.val)) &&& 15 = I.d i)
    (hok : ok8 < 2 ^ 1024 ∧ ok9 < 2 ^ 1024 ∧ ok10 < 2 ^ 1024)
    {okm : ℕ} {c : ℕ → ℕ} {st : St} {s : State} (hE : EncB LO HI okm c st s) (hP : s.P = univ)
    (h : starOK (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) st = true) :
    SClosed I s (D0 I (Tabs.tabOf LO HI ok8 ok9 ok10) s) := by
  have hC : ∀ u : Fin 11, Nat.land (Nat.shiftRight st.C (Nat.mul 10 u)) 1023 = No9.msk (s.col u) :=
    fun u => colw_enc hE hP u
  have key := Star.starX_sound (Star.mkDatX_ok adj deg LO HI ok8 ok9 ok10 auts cap sx sn) I s st.C _ _ hC
    (fun w hw => d0of_lt st.C (rowsOf 10 st.XP) w hw) h
  have e : (fun (w : Fin 11) => univ.filter fun (Y : Finset (Fin 11)) =>
      (d0of (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) st.C
        ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) x)
        ((rowsOf 10 st.XP).map fun x => cnt (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn)
          ((mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn).FULL ^^^ x)) w).testBit (No9.msk Y) = true) =
      D0 I (Tabs.tabOf LO HI ok8 ok9 ok10) s := by
    funext w; ext Y
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact d0of_mem hadj hdeg hok hE hP w Y
  rw [e] at key; exact key

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
