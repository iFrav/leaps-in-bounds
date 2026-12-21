module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsSound
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverLocal

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

def am (A : List ℕ) (i : ℕ) : ℕ := A.getD i 0

def pairSum (J : ℕ) (g : ℕ → ℕ → ℕ) : ℕ :=
  sum10 fun a => bif bit J a then sum10 (fun b => bif bit J b && !Nat.beq a b then g a b else 0) else 0

def cutP (A : List ℕ) (J k : ℕ) : ℕ :=
  pairSum J (fun a b => bif bit (am A a) b then 2 else 5) + 2 * k * sum10 (fun a => bif bit J a then pc (am A a) else 0) +
    11 * (k * (k + 1))
def cutN (A : List ℕ) (J k : ℕ) : ℕ := pairSum J (fun a b => pc (am A a &&& am A b)) + 18 * k * pc J
def cutCP (J k a : ℕ) : ℕ := bif bit J a then 2 * k else 0
def cutCN (A : List ℕ) (J a : ℕ) : ℕ :=
  bif bit J a then sum10 (fun b => bif bit J b && !Nat.beq a b then
    (bif bit (am A a) b then 0 else 1) + (bif bit (am A b) a then 0 else 1) else 0) else 0

variable {A : List ℕ} {e : Fin 10 → ℕ}

theorem pairSum_eq (J : ℕ) (g : ℕ → ℕ → ℕ) :
    (pairSum J g : ℤ) = ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag, (g p.1 p.2 : ℤ) := by
  rw [offDiag_sum _ (fun a b : Fin 10 => ((g a b : ℕ) : ℤ)), pairSum, sum10_eq, Nat.cast_sum, ← sum_bit_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [bit_eq]
  cases ha : J.testBit a
  · simp
  · simp only [Bool.cond_true, ite_true]
    rw [sum10_eq, Nat.cast_sum, ← sum_bit_eq]
    refine sum_congr rfl fun b _ => ?_
    rw [bit_eq]
    cases hb : J.testBit b
    · simp
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Fin.val_inj]

abbrev instA (A : List ℕ) (e : Fin 10 → ℕ) : Inst := inst0 (fun i => am A i) e

theorem sum_cond_bit (J : ℕ) (g : ℕ → ℕ) :
    ((sum10 fun a => bif bit J a then g a else 0 : ℕ) : ℤ) = ∑ a ∈ (setOf J : Finset (Fin 10)), (g a : ℤ) := by
  rw [sum10_eq, Nat.cast_sum, ← sum_bit_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [bit_eq]; cases J.testBit a <;> simp

theorem offDiag_swap (s : Finset (Fin 10)) (f : Fin 10 → Fin 10 → ℤ) :
    ∑ p ∈ s.offDiag, f p.2 p.1 = ∑ p ∈ s.offDiag, f p.1 p.2 := by
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · simp only [mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩
  · simp only [mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩

theorem mem_H_am (i j : Fin 10) : j ∈ (instA A e).H i ↔ (am A i).testBit j = true := mem_setOf

theorem cutCN_sum (J : ℕ) :
    ∑ a : Fin 10, (cutCN A J a : ℤ) * e a = ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag,
      ((if p.2 ∈ (instA A e).H p.1 then 0 else 1 : ℤ) * (e p.1 + e p.2)) := by
  set S : Finset (Fin 10) := setOf J
  set n : Fin 10 → Fin 10 → ℤ := fun x y => if y ∈ (instA A e).H x then 0 else 1
  have h1 : ∑ p ∈ S.offDiag, n p.1 p.2 * (e p.1 + e p.2) =
      ∑ p ∈ S.offDiag, (n p.1 p.2 + n p.2 p.1) * e p.1 := by
    have := offDiag_swap S (fun x y => n y x * e x)
    calc ∑ p ∈ S.offDiag, n p.1 p.2 * ((e p.1 : ℤ) + e p.2)
        = ∑ p ∈ S.offDiag, n p.1 p.2 * (e p.1 : ℤ) + ∑ p ∈ S.offDiag, n p.1 p.2 * (e p.2 : ℤ) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ = ∑ p ∈ S.offDiag, n p.1 p.2 * (e p.1 : ℤ) + ∑ p ∈ S.offDiag, n p.2 p.1 * (e p.1 : ℤ) := by rw [this]
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h1, offDiag_sum _ (fun x y => (n x y + n y x) * (e x : ℤ)), ← sum_bit_eq]
  refine sum_congr rfl fun a _ => ?_
  simp only [cutCN, bit_eq]
  cases ha : J.testBit a
  · simp
  · simp only [Bool.cond_true, ite_true]
    have hr : ∀ b : Fin 10, (if a ≠ b then (n a b + n b a) * (e a : ℤ) else 0) =
        (if a ≠ b then n a b + n b a else 0) * e a := fun b => by split_ifs <;> simp
    rw [sum_congr rfl fun b _ => hr b, ← sum_mul]
    congr 1
    rw [sum10_eq, Nat.cast_sum, ← sum_bit_eq]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab; cases J.testBit a <;> simp
    · have hne : (a.val == b.val) = false := by simpa using fun h => hab (Fin.ext h)
      have hab' : ¬ (a : ℕ) = b := fun h => hab (Fin.ext h)
      cases hb : J.testBit b
      · simp
      · simp only [ite_true, hab, ne_eq, not_false_eq_true, n, mem_H_am]
        cases (am A a).testBit b <;> cases (am A b).testBit a <;> simp [hab']

theorem card_H_am {i : Fin 10} (hA : am A i < 1024) : ((instA A e).H i).card = pc (am A i) := (pc_setOf hA).symm

theorem card_HH_am {i j : Fin 10} (hA : am A i < 1024) :
    ((instA A e).H i ∩ (instA A e).H j).card = pc (am A i &&& am A j) := by
  rw [pc_setOf (lt_of_le_of_lt Nat.and_le_left hA), setOf_land]; rfl

theorem cut_val (hA : ∀ i : Fin 10, am A i < 1024) (he : ∀ i, e i ≤ 2) (J k : ℕ) (hJ : J < 1024) :
    ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag, (instA A e).B p.1 p.2 -
        2 * (k : ℤ) * ∑ a ∈ (setOf J : Finset (Fin 10)), (instA A e).c a + 11 * k * (k + 1) =
      ((cutP A J k : ℤ) + ∑ a : Fin 10, (cutCP J k a : ℤ) * e a) -
        ((cutN A J k : ℤ) + ∑ a : Fin 10, (cutCN A J a : ℤ) * e a) := by
  set S : Finset (Fin 10) := setOf J
  set I := instA A e
  have hd : ∀ a, (I.d a : ℤ) = 10 - e a := fun a => by
    simp only [Inst.d, I, inst0]; have := he a; omega
  have hB : ∀ a b : Fin 10, I.B a b = (if b ∈ I.H a then 2 else 5) - ((I.H a ∩ I.H b).card : ℤ) -
      (if b ∈ I.H a then 0 else 1) * ((e a : ℤ) + e b) := fun a b => by
    simp only [Inst.B, Inst.L, hd]; split_ifs <;> ring
  have hc : ∀ a, I.c a = 9 - e a - (I.H a).card := fun a => by
    simp only [Inst.c, Inst.h, hd]; ring

  have h25 : ((pairSum J fun a b => bif bit (am A a) b then 2 else 5 : ℕ) : ℤ) =
      ∑ p ∈ S.offDiag, (if p.2 ∈ I.H p.1 then 2 else 5 : ℤ) := by
    rw [pairSum_eq]; refine sum_congr rfl fun p _ => ?_
    have hm := mem_H_am (A := A) (e := e) p.1 p.2
    rw [bit_eq]
    cases hb : (am A p.1).testBit p.2
    · have : p.2 ∉ I.H p.1 := fun h => by rw [hm.1 h] at hb; exact Bool.noConfusion hb
      simp [this]
    · have : p.2 ∈ I.H p.1 := hm.2 hb
      simp [this]
  have hlam : ((pairSum J fun a b => pc (am A a &&& am A b) : ℕ) : ℤ) =
      ∑ p ∈ S.offDiag, ((I.H p.1 ∩ I.H p.2).card : ℤ) := by
    rw [pairSum_eq]; exact sum_congr rfl fun p _ => by rw [card_HH_am (hA p.1)]
  have hh : ((sum10 fun a => bif bit J a then pc (am A a) else 0 : ℕ) : ℤ) = ∑ a ∈ S, ((I.H a).card : ℤ) := by
    rw [sum_cond_bit]; exact sum_congr rfl fun a _ => by rw [card_H_am (hA a)]
  have hcp : ∑ a : Fin 10, (cutCP J k a : ℤ) * e a = ∑ a ∈ S, 2 * (k : ℤ) * e a := by
    rw [← sum_bit_eq]; refine sum_congr rfl fun a _ => ?_
    simp only [cutCP, bit_eq]; cases J.testBit a <;> simp
  have hpc : (pc J : ℤ) = S.card := by rw [pc_setOf hJ]
  have hcn := cutCN_sum (A := A) (e := e) J
  simp only [cutP, cutN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h25, hlam, hh, hcp, hpc, hcn]
  simp only [hB, hc, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
