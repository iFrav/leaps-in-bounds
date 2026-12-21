module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsSound
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TwoBinMin

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

theorem testBit_foldl_bor {α : Type} (l : List α) (c : α → Bool) (g : α → ℕ) (acc x : ℕ) :
    (l.foldl (fun a v => bif c v then a ||| g v else a) acc).testBit x = true ↔
      acc.testBit x = true ∨ ∃ v ∈ l, c v = true ∧ (g v).testBit x = true := by
  induction l generalizing acc with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih]
    cases hc : c v
    · simp [hc]
    · simp only [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨u, hu, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨v, Or.inl rfl, hc, h⟩
        · exact Or.inr ⟨u, Or.inr hu, h⟩
      · rintro (h | ⟨u, rfl | hu, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h.2)
        · exact Or.inr ⟨u, hu, h⟩

theorem testBit_foldl_or {α : Type} (l : List α) (g : α → ℕ) (acc x : ℕ) :
    (l.foldl (fun a v => a ||| g v) acc).testBit x = true ↔
      acc.testBit x = true ∨ ∃ v ∈ l, (g v).testBit x = true := by
  have := testBit_foldl_bor l (fun _ => true) g acc x
  simp only [Bool.cond_true, true_and] at this
  exact this

theorem testBit_UM_xor {y x : ℕ} (hx : x < 1024) : (UM ^^^ y).testBit x = !y.testBit x := by
  rw [Nat.testBit_xor, UM_bit hx]; simp

theorem testBit_one_shl (m x : ℕ) : (1 <<< m).testBit x = decide (m = x) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

variable {I : Inst} {cfg : Cfg}

theorem cRR_zero_tv (w : Fin 11) : cRR (graphOf I cfg) 0 (tv w) = (cfg.M w).card := by
  unfold cRR
  rw [sum22]
  simp only [ar_tv_zero, mul_zero, zero_add, ar_zero_sv, one_mul, ar_tv_sv, sum_ind10, ar_zero_tv, zero_mul,
    Finset.sum_const_zero, add_zero]

theorem degR_zero : degR (graphOf I cfg) 0 = 10 := by
  unfold degR
  rw [sum22]
  simp [ar, adj_zero_sv, not_adj_zero_tv]

theorem col_deg (hr : Real I cfg) (w : Fin 11) :
    8 ≤ (cfg.M w).card + (cfg.Yr w).card ∧ (cfg.M w).card + (cfg.Yr w).card ≤ 10 ∧
      (cfg.M w).card + 4 ≤ (cfg.M w).card + (cfg.Yr w).card := by
  have hd := hr.2.1 (tv w)
  have e1 : ((graphOf I cfg).degree (tv w) : ℤ) = (cfg.M w).card + (cfg.Yr w).card := by
    rw [← degree_card, degR_tv]
  have hb := codeg_blue hr.1 (tv_ne_zero w).symm (not_adj_zero_tv w)
  rw [cRR_zero_tv, degR_zero, degR_tv] at hb
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem bins_rest (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) (w : Fin 11) :
    0 ≤ (∑ a ∈ J, I.c a) - zJ cfg J w - ∑ a ∈ J, ((cfg.X a ∩ cfg.Yr w).card : ℤ) ∧
      ((cfg.Yr w).card = 10 →
        (∑ a ∈ J, I.c a) - zJ cfg J w - ∑ a ∈ J, ((cfg.X a ∩ cfg.Yr w).card : ℤ) = 0) := by
  set Y := cfg.Yr w
  set R := (univ.erase w) \ Y
  have hwY : w ∉ Y := by simp [Y, Cfg.Yr]
  have hYsub : Y ⊆ univ.erase w := fun v hv => Finset.mem_erase.2 ⟨fun h => hwY (h ▸ hv), Finset.mem_univ v⟩
  have hRc : R.card + Y.card = 10 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hYsub
    have h10 : (univ.erase w).card = 10 := by simp
    rw [h10] at h1; exact h1
  have hsplit : ∀ F : Fin 11 → ℤ, ∑ v, F v = F w + ∑ v ∈ Y, F v + ∑ v ∈ R, F v := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), add_assoc, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hYsub]
  have hY := sum_zJ_sub (cfg := cfg) J Y
  have hall : ∑ v : Fin 11, (zJ cfg J v : ℤ) = ∑ a ∈ J, I.c a := by rw [← sum_col_J hI hr J]; rfl
  have hR : ∑ v ∈ R, (zJ cfg J v : ℤ) = (∑ a ∈ J, I.c a) - zJ cfg J w - ∑ a ∈ J, ((cfg.X a ∩ Y).card : ℤ) := by
    have := hsplit (fun v => (zJ cfg J v : ℤ)); beta_reduce at this; linarith
  refine ⟨?_, fun h10 => ?_⟩
  · rw [← hR]; exact Finset.sum_nonneg fun v _ => by positivity
  · have : R = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [← hR, this, Finset.sum_empty]

theorem Gn_two {n t : ℕ} (hn : n ≠ 0) :
    2 * (Gn n t : ℤ) = 2 * ((t / n : ℕ) : ℤ) * t - n * ((t / n : ℕ) * ((t / n : ℕ) + 1)) := by
  have hb : Nat.beq n 0 = false := by
    cases h : Nat.beq n 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hn
  simp only [Gn, hb, Bool.cond_false, nmul, nsub, ndiv, nadd]
  set k := t / n
  have hkt : n * k ≤ t := Nat.mul_div_le t n
  have hev : 2 ∣ n * (k * (k + 1)) := Dvd.dvd.mul_left (Nat.even_mul_succ_self k).two_dvd n
  have hle : n * (k * (k + 1)) / 2 ≤ k * t := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have : n * (k * (k + 1)) ≤ 2 * (k * t) := by
        have : n * (k * (k + 1)) = (n * k) * (k + 1) := by ring
        rw [this]
        calc n * k * (k + 1) ≤ t * (k + 1) := Nat.mul_le_mul_right _ hkt
          _ ≤ t * (2 * k) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (k * t) := by ring
      omega
  obtain ⟨q, hq⟩ := hev
  rw [hq, Nat.mul_div_cancel_left q (by norm_num)] at hle ⊢
  rw [Nat.cast_sub hle]
  have hq' : ((n * (k * (k + 1)) : ℕ) : ℤ) = 2 * q := by exact_mod_cast hq
  push_cast at hq' ⊢
  linarith

theorem del4_sub' {rows : List Rw} {J m : ℕ} (hm : m < 1024) (h : (del4 rows J).testBit m = true) :
    (del4s rows J).testBit m = true := by
  unfold del4 at h
  cases hf : d4fast rows J
  · rw [hf, Bool.cond_false] at h; exact h
  · rw [hf, Bool.cond_true] at h
    have hU := UM_bit hm
    simp only [nland, nxor] at h
    rw [Nat.testBit_and, Nat.testBit_xor, hU, testBit_rng _ _ _ _ _ hU, pv_cnt_PS10 hm] at h
    simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not] at h
    unfold d4fast at hf
    simp only [nxor, nsub, nadd, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hf
    obtain ⟨⟨hg, hab⟩, heq⟩ := hf
    have hz := cnt10_le (J &&& m)
    set z := cnt10 (J &&& m)
    have hbz : (d4bz rows J).testBit z = true := by
      rw [heq, Nat.testBit_xor, Nat.testBit_xor, show (2047 : ℕ) = 2 ^ 11 - 1 by norm_num,
        Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      by_cases h1 : z < loZ (d4bz rows J)
      · simp [show z < 11 by omega, show z < hiZ (d4bz rows J) + 1 by omega, h1]
      · have h2 : hiZ (d4bz rows J) < z := by omega
        simp [show z < 11 by omega, show ¬ z < hiZ (d4bz rows J) + 1 by omega, h1]
    unfold d4bz badZ at hbz
    simp only [nlor, nshl, nadd, nmul, ndiv] at hbz
    rw [fold_bit] at hbz
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_range] at hbz
    obtain ⟨z', hz', hc, rfl⟩ := hbz
    unfold del4s
    simp only [nadd, nmul, ndiv, nlor]
    rw [hg, Bool.cond_false, testBit_foldl_bor]
    refine Or.inr ⟨cnt10 (J &&& m), List.mem_range.2 hz', hc, ?_⟩
    rw [eq1024_bit hm]; simp

section Masks
variable {rows : List Rw} {e : List Nat} {fact : Nat} {cfg : Cfg}

theorem pc_enc (M : Finset (Fin 10)) : pc (enc M) = M.card := by
  rw [pc_setOf (enc_lt M), setOf_enc]

theorem setOf_inter_M (J : ℕ) (w : Fin 11) :
    ((setOf (J &&& enc (cfg.M w)) : Finset (Fin 10))).card = zJ cfg (setOf J) w := by
  rw [setOf_land, setOf_enc, zJ]; congr 1; ext i; simp [Cfg.M]

theorem cnt10_enc (J : ℕ) (w : Fin 11) : cnt10 (J &&& enc (cfg.M w)) = zJ cfg (setOf J) w := by
  rw [← card_setOf, setOf_inter_M]

theorem pc_enc_land (J : ℕ) (w : Fin 11) : pc (enc (cfg.M w) &&& J) = zJ cfg (setOf J) w := by
  rw [Nat.land_comm, pc_setOf (lt_of_le_of_lt Nat.and_le_right (enc_lt _)), setOf_inter_M]

theorem testBit_enc_M (w : Fin 11) (i : Fin 10) : (enc (cfg.M w)).testBit i = decide (w ∈ cfg.X i) := by
  rw [testBit_enc_fin]; simp [Cfg.M]

theorem Tz2_eq (z k : ℕ) : (Tz2 z k : ℤ) = ((z : ℤ) - k) * ((z : ℤ) - k - 1) := by
  simp only [Tz2, nmul, nsub, nadd]
  by_cases h : k ≤ z
  · have hb : Nat.ble k z = true := by rw [Nat.ble_eq]; exact h
    simp only [hb, Bool.cond_true]
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · push_cast [Nat.cast_sub h, Nat.cast_sub (show 1 ≤ z - k by omega)]; ring
  · have hb : Nat.ble k z = false := by
      cases hh : Nat.ble k z
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hh) h
    simp only [hb, Bool.cond_false]
    push_cast [Nat.cast_sub (show z ≤ k by omega)]; ring

variable (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true)
  (hreal : Real (instOf rows e fact) cfg) (hf : FactOK (instOf rows e fact) cfg)
include hw hr hreal

theorem del4_false (J : ℕ) (w : Fin 11) : (del4 rows J).testBit (enc (cfg.M w)) = false := by
  have hI := wf_of hw hr
  rcases hb : (del4 rows J).testBit (enc (cfg.M w))
  · rfl
  · exfalso
    replace hb := del4_sub' (enc_lt _) hb
    simp only [del4s, nadd, nmul, ndiv, nlor] at hb
    by_cases hg : (Nat.blt (pc J) 2 || !Nat.blt J 1024) = true
    · rw [hg] at hb; simp at hb
    · have hg' : (Nat.blt (pc J) 2 || !Nat.blt J 1024) = false := by simpa only [Bool.not_eq_true] using hg
      rw [hg', Bool.cond_false, testBit_foldl_bor] at hb
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hb
      obtain ⟨z, -, hc, hz⟩ := hb
      have hJ : J < 1024 := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.blt_eq] at hg'; exact hg'.2
      rw [eq1024_bit (enc_lt _), cnt10_enc] at hz
      have hz' : zJ cfg (setOf J) w = z := by simpa using hz
      generalize CJ rows J / 11 = k at hc
      have key := col4 hI hreal (setOf J) w (k : ℤ)
      have hc' := (Nat.cast_lt (α := ℤ)).2 (by rw [Nat.blt_eq] at hc; exact hc)
      push_cast at hc'
      rw [SOJ_eq hw hr, CJ_eq hw hr, NPJ_eq hJ, Tz2_eq, ← hz'] at hc'
      linarith

omit hw hreal in
include hf in

theorem delG_false (h3 : fact = 3) (w : Fin 11) : (delG rows).testBit (enc (cfg.M w)) = false := by
  rcases hb : (delG rows).testBit (enc (cfg.M w))
  · rfl
  · exfalso
    simp only [delG, nland, nxor, nlor] at hb
    rw [testBit_foldl_bor] at hb
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, Nat.beq_eq] at hb
    obtain ⟨i, hi, hd, hbit⟩ := hb
    rw [Nat.testBit_land, testBit_UM_xor (enc_lt _), cPS10_bit hi (enc_lt _), eq1024_bit (enc_lt _)] at hbit
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbit
    obtain ⟨hx, hne⟩ := hbit
    have hx' : w ∈ cfg.X ⟨i, hi⟩ := by
      have := testBit_enc_M (cfg := cfg) w ⟨i, hi⟩; simp only at this; rw [this] at hx; simpa using hx
    have he := e_zero_of_d (fact := fact) hr hi hd
    have hp1 := (hf.2.2 (by simpa [instOf] using h3)).2 ⟨i, hi⟩ he w hx'
    apply hne
    rw [← card_setOf, setOf_land, setOf_enc]
    exact hp1

theorem neg_false (w : Fin 11) {f : ℕ} (hf' : f = (cfg.M w).card + (cfg.Yr w).card) (i : Fin 10) :
    (Nat.blt (capA rows (enc (cfg.M w)) f i) (pc ((rowAt rows i).a &&& enc (cfg.M w))) &&
      (bit (enc (cfg.M w)) i || Nat.ble 14 ((rowAt rows i).d + f))) = false := by
  have hI := wf_of hw hr
  have hcap := cap_row hI hreal i w
  have hd := row_d (fact := fact) hr i.isLt
  have hHM : pc ((rowAt rows i).a &&& enc (cfg.M w)) = ((instOf rows e fact).H i ∩ cfg.M w).card := by
    rw [pc_setOf (lt_of_le_of_lt Nat.and_le_right (enc_lt _)), setOf_land, setOf_enc]; rfl
  rcases hb : (Nat.blt (capA rows (enc (cfg.M w)) f i) (pc ((rowAt rows i).a &&& enc (cfg.M w))) &&
      (bit (enc (cfg.M w)) i || Nat.ble 14 ((rowAt rows i).d + f)))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, bit_eq, testBit_enc_M,
      decide_eq_true_eq] at hb
    obtain ⟨hlt, hor⟩ := hb
    simp only [capA, bit_eq, testBit_enc_M, nadd, nsub] at hlt
    rw [hHM] at hlt
    have h0 : (0 : ℤ) ≤ ((cfg.X i ∩ cfg.Yr w).card : ℤ) := by positivity
    by_cases hx : w ∈ cfg.X i
    · simp only [hx, decide_true, Bool.cond_true] at hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx)] at hcap
      have : (((instOf rows e fact).H i ∩ cfg.M w).card : ℤ) ≤ 3 := by linarith
      omega
    · simp only [hx, decide_false, Bool.cond_false] at hlt
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx)] at hcap
      have h14 : 14 ≤ (rowAt rows i).d + f := hor.resolve_left hx
      rw [hd] at h14 hlt
      have : (((instOf rows e fact).H i ∩ cfg.M w).card : ℤ) ≤ (instOf rows e fact).d i + f - 14 := by
        rw [hf']; push_cast; linarith
      have hlt' := (Nat.cast_lt (α := ℤ)).2 hlt
      push_cast [Nat.cast_sub h14] at hlt'
      linarith

omit hw hr hreal in
theorem mul_pred_cast (z : ℕ) : ((z * (z - 1) : ℕ) : ℤ) = (z : ℤ) * ((z : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos z with h | h
  · subst h; simp
  · push_cast [Nat.cast_sub (show 1 ≤ z from h)]; ring

theorem bin_row_le (w : Fin 11) {f : ℕ} (hf' : f = (cfg.M w).card + (cfg.Yr w).card) (i : Fin 10) :
    (cfg.X i ∩ cfg.Yr w).card ≤
      min (capA rows (enc (cfg.M w)) f i - pc ((rowAt rows i).a &&& enc (cfg.M w))) (f - pc (enc (cfg.M w))) := by
  have hI := wf_of hw hr
  have hcap := cap_row hI hreal i w
  have hd := row_d (fact := fact) hr i.isLt
  simp only [Fin.eta] at hd
  have hHM : pc ((rowAt rows i).a &&& enc (cfg.M w)) = ((instOf rows e fact).H i ∩ cfg.M w).card := by
    rw [pc_setOf (lt_of_le_of_lt Nat.and_le_right (enc_lt _)), setOf_land, setOf_enc]; rfl
  rw [hHM, pc_enc]
  refine le_min ?_ ?_
  · simp only [capA, bit_eq, testBit_enc_M, nadd, nsub]
    by_cases hx : w ∈ cfg.X i
    · simp only [hx, decide_true, Bool.cond_true]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx)] at hcap
      omega
    · simp only [hx, decide_false, Bool.cond_false]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx)] at hcap
      rw [hd, hf']
      have : (0 : ℤ) ≤ ((instOf rows e fact).H i ∩ cfg.M w).card := by positivity
      omega
  · rw [hf', Nat.add_sub_cancel_left]
    exact Finset.card_le_card Finset.inter_subset_right

include hf in

theorem binOK_false (htb : TwoBinMinStmt) {m f' kind J : ℕ} (hb : binOK rows fact m f' kind J = true) (w : Fin 11)
    (hm : m = enc (cfg.M w)) (hff : f' = (cfg.M w).card + (cfg.Yr w).card ∨ kind = 3) : False := by
  have hI := wf_of hw hr
  subst hm
  have hx : Nat.blt (enc (cfg.M w)) 1024 = true := by rw [Nat.blt_eq]; exact enc_lt _
  simp only [binOK, nadd, nsub, nmul, ndiv, nland, hx, Bool.not_true, Bool.cond_eq_ite, Bool.false_eq_true,
    ite_false] at hb
  split_ifs at hb with hk3 hg hk0 hk2 hany
  ·
    simp only [Bool.and_eq_true, Nat.beq_eq, bit_eq] at hb
    rw [delG_false hr hf hb.1] at hb
    exact absurd hb.2 (by simp)
  ·
    have hf'' : f' = (cfg.M w).card + (cfg.Yr w).card := hff.resolve_right (fun h => hk3 (by simp [h]))
    rw [Bool.and_eq_true] at hb
    have hJ : J < 10 := by simpa using hb.1
    have := neg_false hw hr hreal w hf'' ⟨J, hJ⟩
    simp only at this
    rw [this] at hb; exact absurd hb.2 (by simp)
  ·
    have hf'' : f' = (cfg.M w).card + (cfg.Yr w).card := hff.resolve_right (fun h => hk3 (by simp [h]))
    obtain ⟨i, hi, hneg⟩ := List.any_eq_true.1 hany
    have := neg_false hw hr hreal w hf'' ⟨i, List.mem_range.1 hi⟩
    simp only at this
    rw [this] at hneg; exact absurd hneg (by simp)
  ·
    have hf'' : f' = (cfg.M w).card + (cfg.Yr w).card := hff.resolve_right (fun h => hk3 (by simp [h]))
    subst hf''
    have hJ : J < 1024 := by
      have : J.blt 1024 = true := by
        by_contra h
        exact hk2 (by simp only [Bool.not_eq_true', Bool.and_eq_false_iff]; exact Or.inr (by simpa only [Bool.not_eq_true] using h))
      simpa using this
    have hg2 : (Nat.ble 4 (((cfg.M w).card + (cfg.Yr w).card) - pc (enc (cfg.M w))) &&
        Nat.ble (((cfg.M w).card + (cfg.Yr w).card) - pc (enc (cfg.M w))) 10 &&
        Nat.ble (pc (enc (cfg.M w))) ((cfg.M w).card + (cfg.Yr w).card)) = true := by simpa using hg
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg2
    rw [pc_enc, Nat.add_sub_cancel_left] at hg2
    obtain ⟨⟨hr4, hr10⟩, -⟩ := hg2
    simp only [pc_enc, Nat.add_sub_cancel_left, pc_enc_land] at hb
    set r := (cfg.Yr w).card with hrdef
    set z := zJ cfg (setOf J) w with hzdef
    set y' := ∑ a ∈ (setOf J : Finset (Fin 10)), (cfg.X a ∩ cfg.Yr w).card with hy'
    set C := CJ rows J with hC
    have hCz : (C : ℤ) = ∑ a ∈ (setOf J : Finset (Fin 10)), (instOf rows e fact).c a := CJ_eq hw hr J
    have hrest := bins_rest hI hreal (setOf J) w
    have hy'c : ((y' : ℕ) : ℤ) = ∑ a ∈ (setOf J : Finset (Fin 10)), ((cfg.X a ∩ cfg.Yr w).card : ℤ) := by
      rw [hy']; push_cast; rfl
    rw [← hCz, ← hy'c, ← hzdef, ← hrdef] at hrest
    have hyW : y' ≤ C - z := by have := hrest.1; omega
    have hyW10 : r = 10 → y' = C - z := fun h => by have := hrest.2 h; omega

    have hyL : y' ≤ sum10 fun i => if bit J i = true then
        min (capA rows (enc (cfg.M w)) ((cfg.M w).card + r) i - pc ((rowAt rows i).a &&& enc (cfg.M w))) r
        else 0 := by
      rw [sum10_eq, hy']
      rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin 10))) (p := fun i => J.testBit i = true)]
      have e1 : (univ.filter fun i : Fin 10 => J.testBit i = true) = setOf J := rfl
      rw [e1]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine Finset.sum_le_sum fun i hi => ?_
      rw [bit_eq, ite_eq_left_of_eq_true _ _ (eq_true (mem_setOf.1 hi))]
      have := bin_row_le hw hr hreal w rfl i
      rw [pc_enc, Nat.add_sub_cancel_left] at this
      exact this
    have hmin := htb r (C - z) _ y' hr4 hr10 hyL hyW hyW10

    have key := two_bins hI hreal (setOf J) w ((y' / r : ℕ) : ℤ) (((C - z - y') / (10 - r) : ℕ) : ℤ)
    rw [← hCz, ← hy'c, ← hzdef, ← hrdef] at key
    have g1 := Gn_two (t := y') (show r ≠ 0 by omega)
    have g2 : 2 * (Gn (10 - r) (C - z - y') : ℤ) =
        2 * (((C - z - y') / (10 - r) : ℕ) : ℤ) * ((C : ℤ) - z - y') -
          (10 - (r : ℤ)) * ((((C - z - y') / (10 - r) : ℕ) : ℤ) * ((((C - z - y') / (10 - r) : ℕ) : ℤ) + 1)) := by
      rcases Nat.lt_or_ge r 10 with h | h
      · rw [Gn_two (show 10 - r ≠ 0 by omega)]
        push_cast [Nat.cast_sub (show z ≤ C by omega), Nat.cast_sub (show y' ≤ C - z from hyW),
          Nat.cast_sub (show r ≤ 10 by omega)]
        ring
      · have h10 : r = 10 := by omega
        have h0 := hyW10 h10
        have hc0 : C - z - y' = 0 := by omega
        have hz : ((C : ℤ) - z - y') = 0 := by omega
        rw [hc0, hz, h10]
        norm_num [Gn]
    have hsoj := SOJ_eq hw hr J
    have hnp := NPJ_eq hJ
    have hbz := (Nat.cast_lt (α := ℤ)).2 (by rw [Nat.blt_eq] at hb; exact hb)
    push_cast at hbz
    rw [hsoj, hnp] at hbz
    have hzz : (z : ℤ) * ((z - 1 : ℕ) : ℤ) = (z : ℤ) * ((z : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos z with h | h
      · rw [h]; simp
      · push_cast [Nat.cast_sub (show 1 ≤ z from h)]; ring
    have hmin' := (Nat.cast_le (α := ℤ)).2 hmin
    push_cast at hmin'
    linarith

include hf in

theorem masks_sound (htb : TwoBinMinStmt) {ok8 ok9 ok10 surv : ℕ} {Js : List ℕ} {bins : List (ℕ × ℕ × ℕ × ℕ)}
    (hm : masksOK rows fact ok8 ok9 ok10 surv Js bins = true) (w : Fin 11) :
    (okOf ok8 ok9 ok10 ((cfg.M w).card + (cfg.Yr w).card)).testBit (enc (cfg.M w)) = true := by
  obtain ⟨h8, h10, hsz⟩ := col_deg hreal w
  have hx := enc_lt (cfg.M w)
  have hpc := pc_enc (cfg.M w)
  simp only [masksOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hm
  obtain ⟨⟨⟨⟨-, hB8⟩, hB9⟩, hB10⟩, hC⟩ := hm

  have hgone : ∀ f : ℕ, f = (cfg.M w).card + (cfg.Yr w).card →
      ((UM ^^^ surv) &&& (Js.foldl (fun a J => a ||| del4 rows J) 0 ||| (bif Nat.beq fact 3 then delG rows else 0)) |||
        bins.foldl (fun a b => bif Nat.beq b.2.1 f || Nat.beq b.2.2.1 3 then a ||| (1 <<< b.1) else a) 0).testBit
        (enc (cfg.M w)) = false := by
    intro f hfd
    rcases hb : ((UM ^^^ surv) &&& (Js.foldl (fun a J => a ||| del4 rows J) 0 ||| (bif Nat.beq fact 3 then delG rows else 0)) |||
        bins.foldl (fun a b => bif Nat.beq b.2.1 f || Nat.beq b.2.2.1 3 then a ||| (1 <<< b.1) else a) 0).testBit
        (enc (cfg.M w))
    · rfl
    · exfalso
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with ⟨-, h4 | hG⟩ | hbin
      · rw [testBit_foldl_or] at h4
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h4
        obtain ⟨J, -, hJ⟩ := h4
        rw [del4_false hw hr hreal J w] at hJ; exact absurd hJ (by simp)
      · by_cases h3 : fact = 3
        · have : Nat.beq fact 3 = true := by simp [h3]
          rw [this, Bool.cond_true, delG_false hr hf h3 w] at hG; exact absurd hG (by simp)
        · have : Nat.beq fact 3 = false := by
            cases hh : Nat.beq fact 3
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hh) h3
          rw [this, Bool.cond_false, Nat.zero_testBit] at hG; exact absurd hG (by simp)
      · rw [testBit_foldl_bor] at hbin
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Bool.or_eq_true, Nat.beq_eq,
          testBit_one_shl, decide_eq_true_eq] at hbin
        obtain ⟨b, hbm, hcond, heq⟩ := hbin
        exact binOK_false hw hr hreal hf htb (hC b hbm) w heq (hcond.imp (fun h => h.trans hfd) id)
  have hneed : ∀ f ok : ℕ, f = (cfg.M w).card + (cfg.Yr w).card →
      (upTo 6 &&& upTo (f - 4) &&& (UM ^^^ ok) &&& (UM ^^^ ((UM ^^^ surv) &&&
        (Js.foldl (fun a J => a ||| del4 rows J) 0 ||| (bif Nat.beq fact 3 then delG rows else 0)) |||
        bins.foldl (fun a b => bif Nat.beq b.2.1 f || Nat.beq b.2.2.1 3 then a ||| (1 <<< b.1) else a) 0))) = 0 →
      ok.testBit (enc (cfg.M w)) = true := by
    intro f ok hfd h0
    have := congrArg (fun y => y.testBit (enc (cfg.M w))) h0
    simp only [Nat.zero_testBit, Nat.testBit_land, testBit_UM_xor hx, hgone f hfd,
      upTo_bit (show 6 < 11 by norm_num) hx, upTo_bit (show f - 4 < 11 by omega) hx, hpc] at this
    simp only [Bool.not_false, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
      Bool.not_eq_false'] at this
    rcases this with (h | h) | h
    · omega
    · omega
    · exact h
  generalize hfd : (cfg.M w).card + (cfg.Yr w).card = f at h8 h10 hsz ⊢
  interval_cases f
  · simpa [okOf] using hneed 8 ok8 hfd.symm hB8
  · simpa [okOf] using hneed 9 ok9 hfd.symm hB9
  · simpa [okOf] using hneed 10 ok10 hfd.symm hB10

end Masks

theorem tab_sound (htb : TwoBinMinStmt) {rows : List Rw} {e : List Nat} {fact LO HI ok8 ok9 ok10 surv : ℕ}
    {Js : List ℕ} {bins : List (ℕ × ℕ × ℕ × ℕ)} {low : List ℕ}
    (h : tabOK rows e fact LO HI ok8 ok9 ok10 surv Js bins low = true) :
    WF (instOf rows e fact) ∧ TabSound (instOf rows e fact) (tabOf LO HI ok8 ok9 ok10) := by
  simp only [tabOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hr⟩, hp⟩, hm⟩, -⟩ := h
  refine ⟨wf_of hw hr, fun cfg hreal hf => ⟨fun i j hij => pairs_sound hw hr hp cfg hreal hf i j hij, fun w => ?_⟩⟩
  simp only [tabOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact masks_sound hw hr hreal hf htb hm w

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

theorem tab_sound' {rows : List Rw} {e : List Nat} {fact LO HI ok8 ok9 ok10 surv : ℕ}
    {Js : List ℕ} {bins : List (ℕ × ℕ × ℕ × ℕ)} {low : List ℕ}
    (h : tabOK rows e fact LO HI ok8 ok9 ok10 surv Js bins low = true) :
    WF (instOf rows e fact) ∧ TabSound (instOf rows e fact) (tabOf LO HI ok8 ok9 ok10) :=
  tab_sound twoBinMin h

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
