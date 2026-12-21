module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.ClosedSpecProof

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

def szOf (okm : Nat) : Nat := (List.range 1024).foldl (fun a m => bif okm.testBit m then a ||| (1 <<< pc m) else a) 0

def shOr (sz r : Nat) : Nat := (List.range 11).foldl (fun a s => bif sz.testBit s then a ||| (r <<< s) else a) 0

def reach (sz : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => shOr sz (reach sz k)

def colsumOK (rows : List Rw) (ok8 ok9 ok10 : Nat) : Bool :=
  !(reach (szOf (ok8 ||| ok9 ||| ok10)) 11).testBit (sum10 fun i => (rowAt rows i).c)

def preOK (rows : List Rw) (e : List Nat) (fact LO HI ok8 ok9 ok10 surv : Nat) (Js : List Nat)
    (bins : List (Nat × Nat × Nat × Nat)) (low : List Nat) : Bool :=
  tabOK rows e fact LO HI ok8 ok9 ok10 surv Js bins low && colsumOK rows ok8 ok9 ok10

theorem szOf_bit {okm : ℕ} (M : Finset (Fin 10)) (h : okm.testBit (enc M) = true) :
    (szOf okm).testBit M.card = true := by
  unfold szOf
  rw [testBit_foldl_bor]
  refine Or.inr ⟨enc M, List.mem_range.2 (enc_lt M), h, ?_⟩
  rw [pc_enc, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

theorem reach_bit (sz : ℕ) : ∀ (k : ℕ) (t : Fin k → ℕ), (∀ i, t i < 11 ∧ sz.testBit (t i) = true) →
    (reach sz k).testBit (∑ i, t i) = true
  | 0, t, _ => by simp [reach]
  | k + 1, t, ht => by
    rw [Fin.sum_univ_succ]
    simp only [reach, shOr]
    rw [testBit_foldl_bor]
    refine Or.inr ⟨t 0, List.mem_range.2 (ht 0).1, (ht 0).2, ?_⟩
    rw [Nat.testBit_shiftLeft]
    simp only [ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    exact reach_bit sz k (fun i => t i.succ) (fun i => ht i.succ)

theorem colsum_dead {rows : List Rw} {e : List Nat} {fact LO HI ok8 ok9 ok10 : ℕ}
    (hw : wfOK rows e fact = true) (hr : rowsOK rows e = true) (h : colsumOK rows ok8 ok9 ok10 = true)
    (s : State) : NodeDead (instOf rows e fact) (tabOf LO HI ok8 ok9 ok10) s := by
  right; right; right
  rintro ⟨t, ht, hsum⟩
  have hb : ∀ w, t w < 11 ∧ (szOf (ok8 ||| ok9 ||| ok10)).testBit (t w) = true := by
    intro w
    obtain ⟨f, hf, M, hM, hc⟩ := ht w
    simp only [tabOf, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    refine ⟨by rw [← hc]; have := M.card_le_univ; simp at this; omega, ?_⟩
    rw [← hc]
    apply szOf_bit
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    unfold okOf at hM
    rw [Nat.testBit_or, Nat.testBit_or]
    rcases hf with rfl | rfl | rfl <;> simp_all
  have hbit := reach_bit _ 11 t hb
  have hs : (∑ w, t w) = sum10 fun i => (rowAt rows i).c := by
    rw [sum10_eq]
    have : ((∑ w, t w : ℕ) : ℤ) = ∑ i : Fin 10, ((rowAt rows i).c : ℤ) := by
      rw [hsum]; exact Finset.sum_congr rfl fun i _ => (row_c hw hr i.isLt).symm
    exact_mod_cast this
  unfold colsumOK at h
  rw [← hs, hbit] at h
  exact absurd h (by decide)

theorem pre_sound {rows : List Rw} {e : List Nat} {fact LO HI ok8 ok9 ok10 surv : ℕ} {Js : List ℕ}
    {bins : List (ℕ × ℕ × ℕ × ℕ)} {low : List ℕ}
    (h : preOK rows e fact LO HI ok8 ok9 ok10 surv Js bins low = true) :
    ∀ cfg, Real (instOf rows e fact) cfg → FactOK (instOf rows e fact) cfg → False := by
  unfold preOK at h
  obtain ⟨ht, hc⟩ := Bool.and_eq_true_iff.1 h
  have ht' := ht
  unfold tabOK at ht'
  simp only [Bool.and_eq_true] at ht'
  obtain ⟨hI, hT⟩ := tab_sound' ht
  exact closedSpec _ _ [] hI hT (fun σ hσ => absurd hσ (List.not_mem_nil))
    (Closed.dead s0 (colsum_dead ht'.1.1.1.1 ht'.1.1.1.2 hc s0))

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
