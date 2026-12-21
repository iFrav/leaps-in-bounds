module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Bits
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Interface

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset

def cnt10 (x : Nat) : Nat := ((List.range 10).map fun t => (x.testBit t).toNat).sum

theorem pc_all : (List.range 1024).all (fun x => pc x == cnt10 x) = true := by decide +kernel

theorem pc_eq {x : Nat} (hx : x < 1024) : pc x = cnt10 x := by
  have := List.all_eq_true.1 pc_all x (List.mem_range.2 hx)
  simpa using this

theorem card_setOf (x : Nat) : (setOf x : Finset (Fin 10)).card = cnt10 x := by
  rw [setOf, Finset.card_filter, Fin.sum_univ_eq_sum_range (fun t => if x.testBit t = true then 1 else 0)]
  simp only [cnt10, Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases x.testBit 0 <;> cases x.testBit 1 <;> cases x.testBit 2 <;> cases x.testBit 3 <;> cases x.testBit 4 <;>
    cases x.testBit 5 <;> cases x.testBit 6 <;> cases x.testBit 7 <;> cases x.testBit 8 <;> cases x.testBit 9 <;> rfl

theorem pc_setOf {x : Nat} (hx : x < 1024) : pc x = (setOf x : Finset (Fin 10)).card := by
  rw [pc_eq hx, card_setOf]

theorem UM_all : (List.range 1024).all (fun m => UM.testBit m) = true := by decide +kernel

theorem UM_bit {m : Nat} (hm : m < 1024) : UM.testBit m = true := by
  simpa using List.all_eq_true.1 UM_all m (List.mem_range.2 hm)

theorem cPS10_all : (List.range 10).all (fun i => (List.range 1024).all fun m =>
    (getL cPS10 i).testBit m == m.testBit i) = true := by decide +kernel

theorem cPS10_bit {i m : Nat} (hi : i < 10) (hm : m < 1024) : (getL cPS10 i).testBit m = m.testBit i := by
  have := List.all_eq_true.1 (List.all_eq_true.1 cPS10_all i (List.mem_range.2 hi)) m (List.mem_range.2 hm)
  simpa using this

theorem upTo_all : (List.range 11).all (fun k => (List.range 1024).all fun m =>
    (upTo k).testBit m == decide (pc m ≤ k)) = true := by decide +kernel

theorem upTo_bit {k m : Nat} (hk : k < 11) (hm : m < 1024) : (upTo k).testBit m = decide (pc m ≤ k) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 upTo_all k (List.mem_range.2 hk)) m (List.mem_range.2 hm)
  simpa using this

theorem cPS10_len : cPS10.length = 10 := by decide

theorem cntN_eq (Ps : List Nat) (x b : Nat) :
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

theorem cntN_PS10 {x m : Nat} (hm : m < 1024) : cntN cPS10 x m = cnt10 (x &&& m) := by
  rw [cntN_eq, cPS10_len, cnt10]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [cPS10_bit (List.mem_range.1 hk) hm, Nat.testBit_land]

theorem cnt10_le (x : Nat) : cnt10 x ≤ 10 := by
  unfold cnt10
  simp only [List.range_succ, List.range_zero, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.nil_append]
  cases x.testBit 0 <;> cases x.testBit 1 <;> cases x.testBit 2 <;> cases x.testBit 3 <;> cases x.testBit 4 <;>
    cases x.testBit 5 <;> cases x.testBit 6 <;> cases x.testBit 7 <;> cases x.testBit 8 <;> cases x.testBit 9 <;>
    decide

theorem pv_cnt_PS10 {x m : Nat} (hm : m < 1024) : pv (cntL cPS10 x ⟨0, 0, 0, 0⟩) m = cnt10 (x &&& m) := by
  rw [pv_cntL_zero _ _ _ (by rw [cntN_PS10 hm]; have := cnt10_le (x &&& m); omega), cntN_PS10 hm]

theorem eq1024_bit {x m z : Nat} (hm : m < 1024) :
    (eq1024 (cntL cPS10 x ⟨0, 0, 0, 0⟩) z).testBit m = decide (cnt10 (x &&& m) = z) := by
  rw [eq1024, testBit_rng _ _ _ _ _ (UM_bit hm), pv_cnt_PS10 hm]
  by_cases h : cnt10 (x &&& m) = z <;> simp [h]; omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
