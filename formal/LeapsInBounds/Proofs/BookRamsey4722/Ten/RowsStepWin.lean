module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsBlk

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def cnt11 (x : Nat) : Nat := ((List.range 11).map fun t => (x.testBit t).toNat).sum

theorem sum_toNat_le (f : Nat → Bool) (n : Nat) : ((List.range n).map fun t => (f t).toNat).sum ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have : (f n).toNat ≤ 1 := Bool.toNat_le _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem cnt11_le (x : Nat) : cnt11 x ≤ 11 := sum_toNat_le _ 11

theorem cntN_eq' (Ps : List Nat) (x b : Nat) :
    cntN Ps x b = ((List.range Ps.length).map fun k => (x.testBit k && (getL Ps k).testBit b).toNat).sum := by
  induction Ps generalizing x with
  | nil => simp [cntN]
  | cons P Ps ih =>
    rw [cntN, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · simp only [getL]; cases x.testBit 0 <;> cases P.testBit b <;> rfl
    · congr 1
      apply List.map_congr_left
      intro k _
      simp [Function.comp, getL, Nat.testBit_shiftRight, Nat.add_comm]

theorem cntN_PS {x y : Nat} (hy : y < 2048) : cntN cPS x y = cnt11 (x &&& y) := by
  rw [cntN_eq', cPS_length, cnt11]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [cPS_testBit (List.mem_range.1 hk) hy, Nat.testBit_and]

theorem pv_cnt_PS {x y : Nat} (hy : y < 2048) : pv (cntL cPS x ⟨0, 0, 0, 0⟩) y = cnt11 (x &&& y) := by
  rw [pv_cntL_zero _ _ _ (by rw [cntN_PS hy]; have := cnt11_le (x &&& y); omega), cntN_PS hy]

theorem cPS_all_lt : cPS.all (fun P => decide (P < 2 ^ 2048)) = true := by decide +kernel

set_option exponentiation.threshold 30000 in
theorem cPS_lt {P : Nat} (h : P ∈ cPS) : P < 2 ^ 2048 := by
  have := List.all_eq_true.1 cPS_all_lt P h; simpa using this

theorem cntL_lt {m : Nat} (Ps : List Nat) (hPs : ∀ P ∈ Ps, P < 2 ^ m) (x : Nat) (q : Pl)
    (h0 : q.c0 < 2 ^ m) (h1 : q.c1 < 2 ^ m) (h2 : q.c2 < 2 ^ m) (h3 : q.c3 < 2 ^ m) :
    (cntL Ps x q).c0 < 2 ^ m ∧ (cntL Ps x q).c1 < 2 ^ m ∧ (cntL Ps x q).c2 < 2 ^ m ∧ (cntL Ps x q).c3 < 2 ^ m := by
  induction Ps generalizing x q with
  | nil => exact ⟨h0, h1, h2, h3⟩
  | cons P Ps ih =>
    have hP := hPs P (List.mem_cons_self ..)
    have hand : ∀ a b : Nat, a < 2 ^ m → a &&& b < 2 ^ m := fun a b ha => lt_of_le_of_lt Nat.and_le_left ha
    simp only [cntL]
    cases bit x 0
    · exact ih (fun P' h => hPs P' (List.mem_cons_of_mem _ h)) _ _ h0 h1 h2 h3
    · exact ih (fun P' h => hPs P' (List.mem_cons_of_mem _ h)) _ _ (Nat.xor_lt_two_pow h0 hP)
        (Nat.xor_lt_two_pow h1 (hand _ _ h0)) (Nat.xor_lt_two_pow h2 (hand _ _ h1))
        (Nat.xor_lt_two_pow h3 (hand _ _ h2))

set_option exponentiation.threshold 30000 in
theorem cnt_lt (x : Nat) :
    (cntL cPS x ⟨0, 0, 0, 0⟩).c0 < 2 ^ 2048 ∧ (cntL cPS x ⟨0, 0, 0, 0⟩).c1 < 2 ^ 2048 ∧
      (cntL cPS x ⟨0, 0, 0, 0⟩).c2 < 2 ^ 2048 ∧ (cntL cPS x ⟨0, 0, 0, 0⟩).c3 < 2 ^ 2048 :=
  cntL_lt cPS (fun _ h => cPS_lt h) x _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    (Nat.two_pow_pos _)

def qrOf (d : Dat) (x : Nat) : Pl :=
  ⟨(cnt d x).c0 * d.REP, (cnt d x).c1 * d.REP, (cnt d x).c2 * d.REP, (cnt d x).c3 * d.REP⟩

def winR (d : Dat) (r x L' Dp : Nat) : Nat :=
  Dp &&& geP L' (qrOf d x) ((rmAt d.RMS r).l0 &&& L') ((rmAt d.RMS r).l1 &&& L') ((rmAt d.RMS r).l2 &&& L')
      ((rmAt d.RMS r).l3 &&& L') &&&
    (L' ^^^ geP L' (qrOf d x) ((rmAt d.RMS r).h0 &&& L') ((rmAt d.RMS r).h1 &&& L') ((rmAt d.RMS r).h2 &&& L')
      ((rmAt d.RMS r).h3 &&& L'))

theorem rmAt_mkDat {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap r : Nat}
    (hr : r < 10) : rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r = rmOf LO HI r := by
  show rmAt ((List.range 10).map (rmOf LO HI)) r = rmOf LO HI r
  interval_cases r <;> rfl

theorem tab4_lt (T i j : Nat) : tab4 T i j < 16 := by
  unfold tab4; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

set_option exponentiation.threshold 30000 in

theorem winR_testBit {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {r j y : Nat} (x L' Dp : Nat) (hr : r < 10) (hj : j < 10) (hjr : j ≠ r) (hy : y < 2048)
    (hL : L'.testBit (2049 * j + y) = true) (hhi : tab4 HI r j < 15) :
    (winR (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) r x L' Dp).testBit (2049 * j + y) =
      (Dp.testBit (2049 * j + y) &&
        decide (tab4 LO r j ≤ cnt11 (x &&& y) ∧ cnt11 (x &&& y) ≤ tab4 HI r j)) := by
  have hrm := rmAt_mkDat (adj := adj) (deg := deg) (ok8 := ok8) (ok9 := ok9) (ok10 := ok10) (auts := auts)
    (cap := cap) (LO := LO) (HI := HI) hr
  have hc := cnt_lt x
  have hrep : ∀ c : Nat, c < 2 ^ 2048 → (c * cREP).testBit (2049 * j + y) = c.testBit y := by
    intro c hc'
    rw [cREP_pk, mul_pk_one]
    have h22 : (2 : Nat) ^ 2048 < 2 ^ 2049 := Nat.pow_lt_pow_right (by omega) (by omega)
    exact testBit_pk (fun _ _ => by show c < 2 ^ 2049; omega) hj (by omega)
  have hpv : pv (qrOf (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) x) (2049 * j + y) = cnt11 (x &&& y) := by
    rw [← pv_cnt_PS hy]
    show pv ⟨(cntL cPS x ⟨0, 0, 0, 0⟩).c0 * cREP, (cntL cPS x ⟨0, 0, 0, 0⟩).c1 * cREP,
      (cntL cPS x ⟨0, 0, 0, 0⟩).c2 * cREP, (cntL cPS x ⟨0, 0, 0, 0⟩).c3 * cREP⟩ (2049 * j + y) = _
    simp only [pv, hrep _ hc.1, hrep _ hc.2.1, hrep _ hc.2.2.1, hrep _ hc.2.2.2]
  have hbl : ∀ t (f : Nat → Nat), ((blocksBit r t f) &&& L').testBit (2049 * j + y) = (f j).testBit t := by
    intro t f
    rw [Nat.testBit_and, blocksBit_testBit r t f hj hy, hL]
    simp [hjr]
  have hlo := testBit_geP L' (qrOf (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) x)
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).l0 &&& L')
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).l1 &&& L')
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).l2 &&& L')
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).l3 &&& L')
    (tab4 LO r j) (2049 * j + y) hL (tab4_lt _ _ _)
    (by rw [hrm]; exact hbl 0 _) (by rw [hrm]; exact hbl 1 _) (by rw [hrm]; exact hbl 2 _)
    (by rw [hrm]; exact hbl 3 _)
  have hhi' := testBit_geP L' (qrOf (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) x)
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).h0 &&& L')
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).h1 &&& L')
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).h2 &&& L')
    ((rmAt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).RMS r).h3 &&& L')
    (tab4 HI r j + 1) (2049 * j + y) hL (by omega)
    (by rw [hrm]; exact hbl 0 (fun j => tab4 HI r j + 1)) (by rw [hrm]; exact hbl 1 (fun j => tab4 HI r j + 1))
    (by rw [hrm]; exact hbl 2 (fun j => tab4 HI r j + 1)) (by rw [hrm]; exact hbl 3 (fun j => tab4 HI r j + 1))
  unfold winR
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, hlo, hhi', hL, hpv]
  by_cases h1 : tab4 LO r j ≤ cnt11 (x &&& y) <;> by_cases h2 : cnt11 (x &&& y) ≤ tab4 HI r j <;>
    simp [h1, h2] <;> omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
