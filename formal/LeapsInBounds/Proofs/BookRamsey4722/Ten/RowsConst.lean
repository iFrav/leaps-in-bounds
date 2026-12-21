module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Bits

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def pc11 (y : Nat) : Nat := ((List.range 11).filter fun w => y.testBit w).length

theorem cU_eq : cU = 2 ^ 2048 - 1 := by decide +kernel

theorem cU_testBit (y : Nat) : cU.testBit y = decide (y < 2048) := by
  rw [cU_eq, Nat.testBit_two_pow_sub_one]

def psOK : Bool :=
  cPS.length == 11 && (List.range 11).all fun w => (List.range 2048).all fun y => (getL cPS w).testBit y == y.testBit w

theorem psOK_true : psOK = true := by decide +kernel

theorem cPS_length : cPS.length = 11 := by
  have h := psOK_true; unfold psOK at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1

theorem cPS_testBit {w y : Nat} (hw : w < 11) (hy : y < 2048) : (getL cPS w).testBit y = y.testBit w := by
  have h := psOK_true; unfold psOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.2 w hw y hy

def pcOK : Bool := (List.range 2048).all fun y => pv cPC y == pc11 y

theorem pcOK_true : pcOK = true := by decide +kernel

theorem cPC_pv {y : Nat} (hy : y < 2048) : pv cPC y = pc11 y := by
  have h := pcOK_true; unfold pcOK at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h y hy

def poptOK : Bool := (List.range 2048).all fun y => ((cPOPT >>> (4 * y)) &&& 15) == pc11 y

theorem poptOK_true : poptOK = true := by decide +kernel

theorem cPOPT_get {y : Nat} (hy : y < 2048) : (cPOPT >>> (4 * y)) &&& 15 = pc11 y := by
  have h := poptOK_true; unfold poptOK at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h y hy

def ps10OK : Bool :=
  cPS10.length == 10 && (List.range 10).all fun i => (List.range 1024).all fun m => (getL cPS10 i).testBit m == m.testBit i

theorem ps10OK_true : ps10OK = true := by decide +kernel

theorem cPS10_testBit {i m : Nat} (hi : i < 10) (hm : m < 1024) : (getL cPS10 i).testBit m = m.testBit i := by
  have h := ps10OK_true; unfold ps10OK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.2 i hi m hm

def blk (n : Nat) (s : Nat → Nat) (v : Nat) : Nat := (List.range n).foldl (fun a k => a ||| (v <<< s k)) 0

theorem cREP_eq : cREP = blk 10 (fun r => 2049 * r) 1 := by decide +kernel
theorem cL0_eq : cL0 = blk 10 (fun r => 2049 * r) (2 ^ 2048 - 1) := by decide +kernel
theorem cG0_eq : cG0 = blk 10 (fun r => 2049 * r + 2048) 1 := by decide +kernel
theorem cONESK_eq : cONESK = blk 11 (fun w => 1025 * w) (2 ^ 1024 - 1) := by decide +kernel
theorem cGK_eq : cGK = blk 11 (fun w => 1025 * w + 1024) 1 := by decide +kernel

def levOK : Bool :=
  cLEV.length == 12 && (List.range 12).all fun s => (List.range 2048).all fun y => (getL cLEV s).testBit y == (pc11 y == s)

theorem levOK_true : levOK = true := by decide +kernel

theorem cLEV_testBit {s y : Nat} (hs : s < 12) (hy : y < 2048) : (getL cLEV s).testBit y = (pc11 y == s) := by
  have h := levOK_true; unfold levOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.2 s hs y hy

theorem cLEV_lt (s : Nat) (hs : s < 12) : getL cLEV s < 2 ^ 2048 := by
  revert s; decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
