module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsFast
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.FactEdge
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.MaskBound
public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

def instOf (rows : List Rw) (e : List Nat) (fact : Nat) : Inst :=
  ⟨fun i => (rowAt rows i).a, fun i => e.getD i 0, fact, fact == 3⟩

def enc (M : Finset (Fin 10)) : ℕ := ∑ i ∈ M.map Fin.valEmbedding, 2 ^ i

theorem testBit_enc (M : Finset (Fin 10)) (i : ℕ) :
    (enc M).testBit i = decide (∃ h : i < 10, (⟨i, h⟩ : Fin 10) ∈ M) := by
  have h := Finset.toFinset_bitIndices_sum_two_pow (M.map Fin.valEmbedding)
  have : (enc M).testBit i = true ↔ i ∈ M.map Fin.valEmbedding := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, enc, h]
  by_cases hm : ∃ h : i < 10, (⟨i, h⟩ : Fin 10) ∈ M
  · rw [decide_eq_true hm]
    obtain ⟨hi, hm⟩ := hm
    exact this.2 (Finset.mem_map.2 ⟨_, hm, rfl⟩)
  · rw [decide_eq_false hm]
    rcases hb : (enc M).testBit i
    · rfl
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 (this.1 hb)
      exact absurd ⟨j.isLt, hj⟩ hm

theorem testBit_enc_fin (M : Finset (Fin 10)) (i : Fin 10) : (enc M).testBit i = decide (i ∈ M) := by
  rw [testBit_enc]; simp

theorem enc_lt (M : Finset (Fin 10)) : enc M < 1024 := by
  have := Nat.lt_pow_two_of_testBit (enc M) (n := 10) (fun i hi => by
    rw [testBit_enc]; simp only [decide_eq_false_iff_not, not_exists]; intro h; omega)
  simpa using this

theorem setOf_enc (M : Finset (Fin 10)) : (setOf (enc M) : Finset (Fin 10)) = M := by
  ext i; simp [setOf, testBit_enc_fin]

def okOf (ok8 ok9 ok10 f : Nat) : Nat := if f = 8 then ok8 else if f = 9 then ok9 else if f = 10 then ok10 else 0

def tabOf (LO HI ok8 ok9 ok10 : Nat) : Tab :=
  ⟨fun i j => tab4 LO i j, fun i j => tab4 HI i j,
   fun f => univ.filter fun M => (okOf ok8 ok9 ok10 f).testBit (enc M)⟩

theorem all10_iff (p : Nat → Bool) : all10 p = true ↔ ∀ i < 10, p i = true := by
  simp [all10, List.all_eq_true, List.mem_range]

theorem sum10_eq (f : Nat → Nat) : sum10 f = ∑ i : Fin 10, f i := by
  rw [Fin.sum_univ_eq_sum_range f]
  simp only [sum10, Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append]
  ring

theorem mem_setOf {x : Nat} {i : Fin 10} : i ∈ (setOf x : Finset (Fin 10)) ↔ x.testBit i = true := by
  simp [setOf]

theorem setOf_land (x y : Nat) : (setOf (x &&& y) : Finset (Fin 10)) = setOf x ∩ setOf y := by
  ext i; simp [setOf]

section WF
variable {rows : List Rw} {e : List Nat} {fact : Nat}

theorem wf_parts (h : wfOK rows e fact = true) :
    fact ≤ 3 ∧ (∀ i < 10, (rowAt rows i).a < 1024 ∧ (rowAt rows i).a.testBit i = false ∧
      pc (rowAt rows i).a ≤ 3 ∧ e.getD i 0 ≤ 2 ∧
      ∀ j < 10, (rowAt rows i).a.testBit j = (rowAt rows j).a.testBit i) ∧
    (fact = 3 → ∀ i < 10, pc (rowAt rows i).a = 3 ∧ ∀ j < 10, i = j ∨
      (if (rowAt rows i).a.testBit j then pc ((rowAt rows i).a &&& (rowAt rows j).a) = 0
       else pc ((rowAt rows i).a &&& (rowAt rows j).a) ≤ 1)) := by
  simp only [wfOK, Bool.and_eq_true, Nat.ble_eq, all10_iff, Nat.blt_eq, Bool.not_eq_true', bit_eq,
    Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun i hi => ?_, fun h3' i hi => ?_⟩
  · obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := h2 i hi
    refine ⟨ha, hb, hc, hd, fun j hj => ?_⟩
    have := he j hj
    cases h1' : (rowAt rows i).a.testBit j <;> cases h2' : (rowAt rows j).a.testBit i <;> simp_all
  · rcases h3 with h3 | h3
    · exact absurd h3' (Nat.ne_of_beq_eq_false h3)
    · obtain ⟨ha, hb⟩ := h3 i hi
      refine ⟨ha, fun j hj => ?_⟩
      rcases hb j hj with hb | hb
      · exact Or.inl hb
      · right
        cases hbit : (rowAt rows i).a.testBit j <;> simp_all

theorem pc_row (h : wfOK rows e fact = true) {i : Nat} (hi : i < 10) :
    pc (rowAt rows i).a = ((instOf rows e fact).H ⟨i, hi⟩).card := by
  rw [pc_setOf ((wf_parts h).2.1 i hi).1]; rfl

theorem pc_row_land (h : wfOK rows e fact = true) {i j : Nat} (hi : i < 10) (hj : j < 10) :
    pc ((rowAt rows i).a &&& (rowAt rows j).a) =
      ((instOf rows e fact).H ⟨i, hi⟩ ∩ (instOf rows e fact).H ⟨j, hj⟩).card := by
  have hlt : (rowAt rows i).a &&& (rowAt rows j).a < 1024 :=
    lt_of_le_of_lt Nat.and_le_left ((wf_parts h).2.1 i hi).1
  rw [pc_setOf hlt, setOf_land]; rfl

theorem rows_parts (h : rowsOK rows e = true) {i : Nat} (hi : i < 10) :
    (rowAt rows i).d + e.getD i 0 = 10 ∧ (rowAt rows i).c + 1 + pc (rowAt rows i).a = (rowAt rows i).d := by
  have := (all10_iff _).1 h i hi
  simpa [Bool.and_eq_true, Nat.beq_eq] using this

theorem row_d (h : rowsOK rows e = true) {i : Nat} (hi : i < 10) :
    (rowAt rows i).d = (instOf rows e fact).d ⟨i, hi⟩ := by
  have := (rows_parts h hi).1
  simp only [Inst.d, instOf]; omega

theorem row_c (hw : wfOK rows e fact = true) (h : rowsOK rows e = true) {i : Nat} (hi : i < 10) :
    ((rowAt rows i).c : ℤ) = (instOf rows e fact).c ⟨i, hi⟩ := by
  have h1 := (rows_parts h hi).2
  have h2 := row_d (fact := fact) h hi
  have h3 := pc_row hw hi
  simp only [Inst.c, Inst.h]
  rw [← h2, ← h3]; omega

theorem wf_of (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) : WF (instOf rows e fact) := by
  obtain ⟨hf, hrow, hpet⟩ := wf_parts hw
  refine ⟨fun i => ?_, fun i j => ?_, fun i => (hrow i i.isLt).2.2.2.1, fun i => ?_, hf, ?_, fun hp => ?_⟩
  · simp only [Inst.H, instOf, mem_setOf]; rw [(hrow i i.isLt).2.1]; simp
  · simp only [Inst.H, instOf, mem_setOf]; rw [(hrow i i.isLt).2.2.2.2 j j.isLt]
  · have := row_c hw hr i.isLt
    have hd := (rows_parts hr i.isLt).1
    constructor
    · rw [← this]; positivity
    · rw [← this]; have := (rows_parts hr i.isLt).2; omega
  · simp [instOf]
  · have h3 : fact = 3 := by simpa [instOf] using hp
    have hp' := hpet h3
    refine ⟨fun i => ?_, fun i j hj => ?_, fun i j hij hj => ?_⟩
    · rw [Inst.h, ← pc_row hw i.isLt]; exact (hp' i i.isLt).1
    · rcases (hp' i i.isLt).2 j j.isLt with h | h
      · exact absurd (show j ∈ (instOf rows e fact).H i from hj) (by rw [show i = j from Fin.ext h]; simp [Inst.H, instOf, mem_setOf, (hrow j j.isLt).2.1])
      · have hb : (rowAt rows i).a.testBit j = true := by simpa [Inst.H, instOf, mem_setOf] using hj
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb), pc_row_land hw i.isLt j.isLt] at h
        exact Finset.card_eq_zero.1 h
    · rcases (hp' i i.isLt).2 j j.isLt with h | h
      · exact absurd (Fin.ext h) hij
      · have hb : (rowAt rows i).a.testBit j = false := by simpa [Inst.H, instOf, mem_setOf] using hj
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb])), pc_row_land hw i.isLt j.isLt] at h
        exact h

end WF

section Sums
variable {rows : List Rw} {e : List Nat} {fact : Nat}

theorem sum_bit_eq (J : Nat) (g : Fin 10 → ℤ) :
    ∑ a : Fin 10, (if J.testBit a = true then g a else 0) = ∑ a ∈ (setOf J : Finset (Fin 10)), g a := by
  rw [← Finset.sum_filter]; rfl

theorem CJ_eq (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) (J : Nat) :
    (CJ rows J : ℤ) = ∑ a ∈ (setOf J : Finset (Fin 10)), (instOf rows e fact).c a := by
  rw [CJ_spec, CJs, sum10_eq, Nat.cast_sum, ← sum_bit_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bit_eq]
  cases h : J.testBit a <;> simp [row_c hw hr a.isLt]

theorem Bp_form (a b : Nat) : Bp rows a b =
    (if (rowAt rows a).a.testBit b then 5 else (rowAt rows a).d + (rowAt rows b).d - 12) -
      pc ((rowAt rows a).a &&& (rowAt rows b).a) := by
  simp only [Bp, bit_eq, nadd, nsub, nland]
  cases (rowAt rows a).a.testBit b <;> rfl

theorem Bp_eq (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) (a b : Fin 10) :
    (Bp rows a b : ℤ) = (instOf rows e fact).B a b + 3 := by
  have hpa := (wf_parts hw).2.1 a a.isLt
  have hda := (rows_parts hr a.isLt).1
  have hdb := (rows_parts hr b.isLt).1
  have he_a := hpa.2.2.2.1
  have he_b := ((wf_parts hw).2.1 b b.isLt).2.2.2.1
  have hi := pc_row_land (fact := fact) hw a.isLt b.isLt
  have hcap : pc ((rowAt rows a).a &&& (rowAt rows b).a) ≤ 3 := by
    rw [hi]
    calc _ ≤ ((instOf rows e fact).H ⟨a, a.isLt⟩).card := Finset.card_le_card Finset.inter_subset_left
      _ = pc (rowAt rows a).a := (pc_row hw a.isLt).symm
      _ ≤ 3 := hpa.2.2.1
  rw [Bp_form]
  simp only [Inst.B, Inst.L, Inst.H, instOf, mem_setOf, Inst.d]
  have hi' : ((setOf (rowAt rows a).a ∩ setOf (rowAt rows b).a : Finset (Fin 10)).card) =
      pc ((rowAt rows a).a &&& (rowAt rows b).a) := hi.symm
  rw [hi']
  split_ifs with h
  · push_cast [show pc ((rowAt rows a).a &&& (rowAt rows b).a) ≤ 5 by omega]; ring
  · have h1 : 12 ≤ (rowAt rows a).d + (rowAt rows b).d := by omega
    have h2 : pc ((rowAt rows a).a &&& (rowAt rows b).a) ≤ (rowAt rows a).d + (rowAt rows b).d - 12 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_sub (show e.getD a 0 ≤ 10 by omega),
      Nat.cast_sub (show e.getD b 0 ≤ 10 by omega)]
    push_cast
    have : ((rowAt rows a).d : ℤ) = 10 - e.getD a 0 := by omega
    have : ((rowAt rows b).d : ℤ) = 10 - e.getD b 0 := by omega
    linarith

theorem offDiag_sum (s : Finset (Fin 10)) (g : Fin 10 → Fin 10 → ℤ) :
    ∑ p ∈ s.offDiag, g p.1 p.2 = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then g a b else 0 := by
  have : s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by ext p; simp [Finset.mem_offDiag, and_assoc]
  rw [this, Finset.sum_filter, Finset.sum_product]

theorem SOJ_eq (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) (J : Nat) :
    (SOJ rows J : ℤ) = ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag, (instOf rows e fact).B p.1 p.2 +
      3 * (((setOf J : Finset (Fin 10)).card : ℤ) * ((setOf J : Finset (Fin 10)).card) -
        (setOf J : Finset (Fin 10)).card) := by
  have h3 : ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag, ((instOf rows e fact).B p.1 p.2 + 3) =
      ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag, (instOf rows e fact).B p.1 p.2 +
        3 * (((setOf J : Finset (Fin 10)).card : ℤ) * ((setOf J : Finset (Fin 10)).card) -
          (setOf J : Finset (Fin 10)).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
    have : (setOf J : Finset (Fin 10)).card ≤ (setOf J : Finset (Fin 10)).card * (setOf J : Finset (Fin 10)).card :=
      Nat.le_mul_self _
    push_cast [this]; ring
  rw [← h3, offDiag_sum _ (fun a b => (instOf rows e fact).B a b + 3), SOJ_spec, SOJs, sum10_eq, Nat.cast_sum, ← sum_bit_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bit_eq]
  cases ha : J.testBit a
  · simp
  · simp only [Bool.cond_true, ite_true]
    rw [sum10_eq, Nat.cast_sum, ← sum_bit_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [bit_eq]
    cases hb : J.testBit b
    · simp
    · by_cases hab : a = b
      · subst hab; simp
      · have : (a.val == b.val) = false := by simpa using fun h => hab (Fin.ext h)
        simp [hab, Bp_eq hw hr, Fin.val_inj]

theorem NPJ_eq {J : Nat} (hJ : J < 1024) :
    (NPJ J : ℤ) = 3 * (((setOf J : Finset (Fin 10)).card : ℤ) * ((setOf J : Finset (Fin 10)).card) -
      (setOf J : Finset (Fin 10)).card) := by
  simp only [NPJ, nmul, nsub]
  rw [pc_setOf hJ]
  rcases Nat.eq_zero_or_pos (setOf J : Finset (Fin 10)).card with h | h
  · rw [h]; simp
  · push_cast [Nat.cast_sub (show 1 ≤ (setOf J : Finset (Fin 10)).card from h)]; ring

end Sums

section Pairs
variable {rows : List Rw} {e : List Nat} {fact LO HI : Nat}

theorem e_zero_of_d (hr : rowsOK rows e = true) {i : Nat} (hi : i < 10) (h : (rowAt rows i).d = 10) :
    (instOf rows e fact).e ⟨i, hi⟩ = 0 := by
  have := (rows_parts hr hi).1
  simp only [instOf]; omega

theorem pair_sound (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) {i j : Fin 10} (hij : i ≠ j)
    {J : Nat} (hp : pairOK rows fact LO HI i j J = true) (cfg : Cfg) (hreal : Real (instOf rows e fact) cfg)
    (hf : FactOK (instOf rows e fact) cfg) :
    tab4 LO i j ≤ (cfg.X i ∩ cfg.X j).card ∧ (cfg.X i ∩ cfg.X j).card ≤ tab4 HI i j ∧
      tab4 LO j i = tab4 LO i j ∧ tab4 HI j i = tab4 HI i j := by
  have hI := wf_of hw hr
  have hB := Bp_eq hw hr i j
  have hci := row_c hw hr i.isLt
  have hcj := row_c hw hr j.isLt
  have hXi := card_X hI hreal i
  have hXj := card_X hI hreal j
  have hle := inter_le_B hI hreal hij
  simp only [pairOK, jle, factEdge, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, bit_eq, Nat.blt_eq,
    Bool.not_eq_true', nadd, nmul, ndiv] at hp
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hsl⟩, hsh⟩, -⟩ := hp
  refine ⟨?_, ?_, hsl, hsh⟩
  · rcases hlo with ((h | h) | h) | h
    · rw [h]; exact Nat.zero_le _
    · have := inter_ge_size hI hreal i j
      have h' : ((tab4 LO i j : ℕ) : ℤ) + 11 ≤ (rowAt rows i).c + (rowAt rows j).c := by exact_mod_cast h
      exact_mod_cast (show ((tab4 LO i j : ℕ) : ℤ) ≤ (cfg.X i ∩ cfg.X j).card by
        rw [hci, hcj] at h'; exact le_trans (by linarith) this)
    · obtain ⟨⟨⟨⟨hJ0, hJi⟩, hJj⟩, hJ⟩, hineq⟩ := h
      have hmi : i ∈ (setOf J : Finset (Fin 10)) := mem_setOf.2 hJi
      have hmj : j ∈ (setOf J : Finset (Fin 10)) := mem_setOf.2 hJj
      generalize CJ rows J / 11 = k at hineq
      have key := inter_ge_J hI hreal (setOf J) hmi hmj hij (k : ℤ)
      have hz := (Nat.cast_le (α := ℤ)).2 hineq
      push_cast at hz
      rw [SOJ_eq hw hr, CJ_eq hw hr, NPJ_eq hJ, hB] at hz
      have : ((tab4 LO i j : ℕ) : ℤ) ≤ (cfg.X i ∩ cfg.X j).card := by nlinarith
      exact_mod_cast this
    · obtain ⟨⟨⟨hf0, hadj⟩, h10⟩, hk⟩ := h
      have hj : j ∈ (instOf rows e fact).H i := mem_setOf.2 hadj
      have h10' : (instOf rows e fact).e i = 0 ∨ (instOf rows e fact).e j = 0 :=
        h10.imp (e_zero_of_d hr i.isLt) (e_zero_of_d hr j.isLt)
      rcases hk with (⟨h1, hk⟩ | ⟨h2, hk⟩) | ⟨h3, hk⟩
      · have := fact_D_edge hI hreal (hf.1 h1) hj h10'
        have hk' : ((tab4 LO i j : ℕ) : ℤ) + 4 ≤ Bp rows i j := by exact_mod_cast hk
        exact_mod_cast (show ((tab4 LO i j : ℕ) : ℤ) ≤ (cfg.X i ∩ cfg.X j).card by linarith)
      · have := fact_T_edge hI hreal (hf.2.1 h2) hj h10'
        have hk' : ((tab4 LO i j : ℕ) : ℤ) + 3 ≤ Bp rows i j := by exact_mod_cast hk
        exact_mod_cast (show ((tab4 LO i j : ℕ) : ℤ) ≤ (cfg.X i ∩ cfg.X j).card by linarith)
      · have := fact_T_edge hI hreal (hf.2.2 h3).1 hj h10'
        have hp2 := B_pet hI (show (instOf rows e fact).pet = true by simp [instOf, h3]) hj
        have hk' : ((tab4 LO i j : ℕ) : ℤ) ≤ 2 := by exact_mod_cast hk
        exact_mod_cast (show ((tab4 LO i j : ℕ) : ℤ) ≤ (cfg.X i ∩ cfg.X j).card by linarith)
  · rcases hhi with (h | h) | h
    · have h' : (Bp rows i j : ℤ) ≤ tab4 HI i j + 3 := by exact_mod_cast h
      exact_mod_cast (show ((cfg.X i ∩ cfg.X j).card : ℤ) ≤ tab4 HI i j by linarith)
    · have := Finset.card_le_card (Finset.inter_subset_left (s₁ := cfg.X i) (s₂ := cfg.X j))
      have h' : ((rowAt rows i).c : ℤ) ≤ tab4 HI i j := by exact_mod_cast h
      have : ((cfg.X i ∩ cfg.X j).card : ℤ) ≤ (cfg.X i).card := by exact_mod_cast this
      exact_mod_cast (show ((cfg.X i ∩ cfg.X j).card : ℤ) ≤ tab4 HI i j by linarith)
    · have := Finset.card_le_card (Finset.inter_subset_right (s₁ := cfg.X i) (s₂ := cfg.X j))
      have h' : ((rowAt rows j).c : ℤ) ≤ tab4 HI i j := by exact_mod_cast h
      have : ((cfg.X i ∩ cfg.X j).card : ℤ) ≤ (cfg.X j).card := by exact_mod_cast this
      exact_mod_cast (show ((cfg.X i ∩ cfg.X j).card : ℤ) ≤ tab4 HI i j by linarith)

theorem pairs_sound (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) {low : List Nat}
    (hp : pairsOK rows fact LO HI low = true) (cfg : Cfg) (hreal : Real (instOf rows e fact) cfg)
    (hf : FactOK (instOf rows e fact) cfg) (i j : Fin 10) (hij : i ≠ j) :
    tab4 LO i j ≤ (cfg.X i ∩ cfg.X j).card ∧ (cfg.X i ∩ cfg.X j).card ≤ tab4 HI i j := by
  have hall := fun (a b : Fin 10) (hab : a.val < b.val) =>
    pair_sound (LO := LO) (HI := HI) (J := low.getD (lexIdx a b) 0) hw hr (Fin.ne_of_val_ne (Nat.ne_of_lt hab))
      (by
        have := (all10_iff _).1 ((all10_iff _).1 hp a a.isLt) b b.isLt
        have hb : Nat.blt a b = true := by rw [Nat.blt_eq]; exact hab
        simpa [hb] using this) cfg hreal hf
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact ⟨(hall i j h).1, (hall i j h).2.1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hall j i h
    rw [Finset.inter_comm] at h1 h2
    exact ⟨h3 ▸ h1, h4 ▸ h2⟩

theorem pairs_hi14 {rows : List Rw} {fact LO HI : Nat} {low : List Nat} (hp : pairsOK rows fact LO HI low = true)
    (i j : Fin 10) (hij : i ≠ j) : tab4 HI i j ≤ 14 := by
  have key : ∀ a b : Fin 10, a.val < b.val → tab4 HI a b ≤ 14 ∧ tab4 HI b a = tab4 HI a b := by
    intro a b hab
    have := (all10_iff _).1 ((all10_iff _).1 hp a a.isLt) b b.isLt
    have hb : Nat.blt a b = true := by rw [Nat.blt_eq]; exact hab
    simp only [hb, Bool.not_true, Bool.false_or, pairOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at this
    exact ⟨this.2, this.1.2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact (key i j h).1
  · rw [(key j i h).2]; exact (key j i h).1

theorem tab_hi14 {rows : List Rw} {e : List Nat} {fact LO HI ok8 ok9 ok10 surv : Nat} {Js : List Nat}
    {bins : List (Nat × Nat × Nat × Nat)} {low : List Nat}
    (h : tabOK rows e fact LO HI ok8 ok9 ok10 surv Js bins low = true) (i j : Fin 10) (hij : i ≠ j) :
    tab4 HI i j ≤ 14 := by
  simp only [tabOK, Bool.and_eq_true] at h
  exact pairs_hi14 h.1.1.2 i j hij

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by rwa [Nat.blt_eq] at h

theorem lt_of_or_lt {a b k : ℕ} (h : a ||| b < 2 ^ k) : a < 2 ^ k ∧ b < 2 ^ k := by
  constructor <;> refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
  · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2

set_option exponentiation.threshold 1100 in

theorem tab_ok_lt {rows : List Rw} {e : List Nat} {fact LO HI ok8 ok9 ok10 surv : Nat} {Js : List Nat}
    {bins : List (Nat × Nat × Nat × Nat)} {low : List Nat}
    (h : tabOK rows e fact LO HI ok8 ok9 ok10 surv Js bins low = true) :
    ok8 ||| ok9 ||| ok10 < 2 ^ 1024 ∧ ok8 < 2 ^ 1024 ∧ ok9 < 2 ^ 1024 ∧ ok10 < 2 ^ 1024 := by
  unfold tabOK at h
  have h0 : ok8 ||| ok9 ||| ok10 < 2 ^ 1024 := lt_of_blt (Bool.and_eq_true_iff.1 h).2
  obtain ⟨h89, h10⟩ := lt_of_or_lt h0
  obtain ⟨h8, h9⟩ := lt_of_or_lt h89
  exact ⟨h0, h8, h9, h10⟩

end Pairs

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
