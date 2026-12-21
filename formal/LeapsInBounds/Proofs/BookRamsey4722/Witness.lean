module

public import LeapsInBounds.Proofs.BookRamsey4722.F2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open Finset

def bitZ (x k : ℕ) : ℤ := if x.testBit k = true then 1 else 0

def fld (x : ℕ) (v : Fin 10) : ℤ := ((x >>> (4 * v.val)) &&& 15 : ℕ)

def sumR (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem sumR_eq (f : ℕ → ℤ) (n : ℕ) : sumR f n = ∑ v ∈ range n, f v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumR, ih, sum_range_succ]

@[irreducible] def sum10 (f : Fin 10 → ℤ) : ℤ := sumR (fun v => if h : v < 10 then f ⟨v, h⟩ else 0) 10

theorem sum10_eq (f : Fin 10 → ℤ) : sum10 f = ∑ v, f v := by
  rw [sum10, sumR_eq, ← Fin.sum_univ_eq_sum_range (fun v => if h : v < 10 then f ⟨v, h⟩ else 0)]
  exact sum_congr rfl fun v _ => by simp [v.isLt]

def f2Check (dP cP i A I : ℕ) : Bool :=
  let b : Fin 10 → ℤ := fun v => bitZ I v.val
  let d : Fin 10 → ℤ := fun v => fld dP v
  let n := sum10 b
  let D := sum10 fun v => b v * d v
  let C := sum10 fun v => b v * fld cP v
  let n8u := sum10 fun v => b v * (if d v = 8 ∧ i < v.val then 1 else 0)
  let k : Fin 10 → ℤ := fun v => sum10 fun j => b j * bitZ A (16 * v.val + j.val)
  let KK := sum10 fun v => k v * (k v - 1)
  let KD := sum10 fun v => b v * ((2 * d v - 17) * k v)
  let q := C / 11
  decide (2 * (n - 1) * D - 15 * (n * (n - 1)) + n8u * (n8u - 1) - KK - KD
    < 2 * (11 * (q * (q - 1) / 2) + q * (C - 11 * q)))

def forced (A : ℕ) (v j : Fin 10) : Prop := A.testBit (16 * v.val + j.val) = true

instance (A : ℕ) : DecidableRel (forced A) := fun v j => by unfold forced; infer_instance

theorem f2Check_sound (dP cP i A I : ℕ) {T : Type*} [Fintype T] [DecidableEq T] (hT : Fintype.card T = 11)
    (R : Fin 10 → Finset T)
    (hd : ∀ v, 8 ≤ fld dP v ∧ fld dP v ≤ 10) (hc : ∀ v, ((R v).card : ℤ) = fld cP v)
    (hirr : ∀ v, ¬ forced A v v) (hsymm : ∀ v j, forced A v j → forced A j v)
    (hpl : ∀ v j, forced A v j → v ∈ univ.filter (fun x : Fin 10 => x.val ≤ i) ∨
      j ∈ univ.filter (fun x : Fin 10 => x.val ≤ i))
    (hR : ∀ p ∈ (univ.filter fun v : Fin 10 => I.testBit v.val = true).offDiag,
      ((R p.1 ∩ R p.2).card : ℤ) ≤ bbar (univ.filter fun x : Fin 10 => x.val ≤ i) (forced A) (fld dP) p.1 p.2)
    (h : f2Check dP cP i A I = true) : False := by
  set Is := univ.filter fun v : Fin 10 => I.testBit v.val = true
  set P := univ.filter fun x : Fin 10 => x.val ≤ i
  set d : Fin 10 → ℤ := fun v => fld dP v

  have hsum := bbar_sum P (forced A) d Is hirr hsymm hpl hd

  have hb : ∀ (f : Fin 10 → ℤ), sum10 (fun v => bitZ I v.val * f v) = ∑ v ∈ Is, f v := by
    intro f; rw [sum10_eq, sum_filter]; exact sum_congr rfl fun v _ => by simp [bitZ]
  have hn : sum10 (fun v => bitZ I v.val) = (Is.card : ℤ) := by
    have := hb (fun _ => 1); simp only [mul_one] at this; rw [this]; simp
  have hk : ∀ v : Fin 10, sum10 (fun j => bitZ I j.val * bitZ A (16 * v.val + j.val)) = kv (forced A) Is v := by
    intro v; rw [hb]; simp only [kv, bitZ, forced]
  have hn8 : sum10 (fun v => bitZ I v.val * (if d v = 8 ∧ i < v.val then 1 else 0)) =
      ((Is.filter fun x => x ∉ P ∧ d x = 8).card : ℤ) := by
    rw [hb, card_filter]; push_cast
    refine sum_congr rfl fun v _ => ?_
    simp only [P, mem_filter, mem_univ, true_and, not_le]; split_ifs <;> simp_all
  have hC : sum10 (fun v => bitZ I v.val * fld cP v) = ∑ v ∈ Is, ((R v).card : ℤ) := by
    rw [hb]; exact sum_congr rfl fun v _ => (hc v).symm
  have hKD : sum10 (fun v => bitZ I v.val * ((2 * d v - 17) * kv (forced A) Is v)) =
      ∑ v ∈ Is, (2 * d v - 17) * kv (forced A) Is v := hb _
  simp only [f2Check, decide_eq_true_eq] at h
  simp only [hk] at h
  rw [hn, hb, hn8, hC, sum10_eq, hKD] at h

  set C := ∑ v ∈ Is, ((R v).card : ℤ)
  set q := C / 11
  have h2b := twice_b q (C - 11 * q)
  have hq : 0 ≤ q := Int.ediv_nonneg (sum_nonneg fun v _ => by positivity) (by norm_num)
  refine prefix_kill Is R q.toNat (fun a b => bbar P (forced A) d a b) hR ?_
  rw [hT, Int.toNat_of_nonneg hq]
  push_cast
  rw [hsum]
  have : 11 * q + (C - 11 * q) = C := by ring
  rw [this] at h2b
  linarith

theorem f2_reject_sound {T : Type*} [Fintype T] [DecidableEq T] (hT : Fintype.card T = 11) (R : Fin 10 → Finset T)
    (F : Fin 10 → Fin 10 → Prop) [DecidableRel F] (P Is : Finset (Fin 10)) (d c : Fin 10 → ℤ)
    (hd : ∀ v, 8 ≤ d v ∧ d v ≤ 10) (hc : ∀ v, ((R v).card : ℤ) = c v)
    (hirr : ∀ v, ¬ F v v) (hsymm : ∀ v j, F v j → F j v) (hpl : ∀ v j, F v j → v ∈ P ∨ j ∈ P)
    (hR : ∀ p ∈ Is.offDiag, ((R p.1 ∩ R p.2).card : ℤ) ≤ bbar P F d p.1 p.2) (k : ℕ)
    (h : 2 * ((Is.card : ℤ) - 1) * ∑ v ∈ Is, d v - 15 * (Is.card * ((Is.card : ℤ) - 1))
      + ((Is.filter fun x => x ∉ P ∧ d x = 8).card : ℤ) * (((Is.filter fun x => x ∉ P ∧ d x = 8).card : ℤ) - 1)
      - ∑ v, kv F Is v * (kv F Is v - 1) - ∑ v ∈ Is, (2 * d v - 17) * kv F Is v
      < 2 * k * ∑ v ∈ Is, c v - 11 * (k * (k + 1))) : False := by
  have hsum := bbar_sum P F d Is hirr hsymm hpl hd
  have hC : ∑ v ∈ Is, ((R v).card : ℤ) = ∑ v ∈ Is, c v := sum_congr rfl fun v _ => hc v
  refine prefix_kill Is R k (fun a b => bbar P F d a b) hR ?_
  rw [hT, hsum, hC]
  push_cast
  linarith

def bitN (x k : ℕ) : ℕ := (x >>> k) % 2

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumN f n + f n

def fldN (x v : ℕ) : ℕ := (x >>> (4 * v)) % 16

end LeapsInBounds.Proofs.BookRamsey4722
