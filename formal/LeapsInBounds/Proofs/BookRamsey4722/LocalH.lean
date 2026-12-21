module

public import LeapsInBounds.Proofs.BookRamsey4722.GenSound
public import LeapsInBounds.Proofs.BookRamsey4722.F1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open Finset

structure LocalH (dP hP cP : ℕ) where
  H : Fin 10 → Fin 10 → Prop
  [dec : DecidableRel H]
  symm : ∀ a b, H a b → H b a
  irrefl : ∀ a, ¬ H a a
  deg : ∀ v, (univ.filter (H v ·)).card = fldN hP v
  T : Type
  [fT : Fintype T]
  [dT : DecidableEq T]
  cardT : Fintype.card T = 11
  X : Fin 10 → Finset T
  cross : ∀ v, (X v).card = fldN cP v
  pair : ∀ a b, a ≠ b → ((X a ∩ X b).card : ℤ) ≤ bH H (fun v => (fldN dP v : ℤ)) a b
  dRange : ∀ v : Fin 10, 8 ≤ fldN dP v ∧ fldN dP v ≤ 10

attribute [instance] LocalH.dec LocalH.fT LocalH.dT

def Encodes (H : Fin 10 → Fin 10 → Prop) (m A : ℕ) : Prop :=
  ∀ v j : Fin 10, A.testBit (16 * v.val + j.val) = true ↔ (H v j ∧ (v.val < m ∨ j.val < m))

def EncodesR (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] (hP m R : ℕ) : Prop :=
  ∀ v : Fin 10, m ≤ v.val → fldN R v + (univ.filter fun w : Fin 10 => w.val < m ∧ H v w).card = fldN hP v

theorem allN_iff (p : ℕ → Bool) (n : ℕ) : allN p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact h1 k h
      · exact h2
    · intro h; exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

theorem bitN_enc {H : Fin 10 → Fin 10 → Prop} [DecidableRel H] {i A : ℕ} (hA : Encodes H (i + 1) A) (v j : Fin 10)
    (hv : v.val ≤ i) : bitN A (16 * v.val + j.val) = if H v j then 1 else 0 := by
  rw [bitN_eq]
  by_cases h : H v j
  · simp [(hA v j).2 ⟨h, Or.inl (Nat.lt_succ_of_le hv)⟩, h]
  · have : A.testBit (16 * v.val + j.val) = false := by
      by_contra hc; exact h ((hA v j).1 (by simpa using hc)).1
    simp [this, h]

theorem pc10_common {H : Fin 10 → Fin 10 → Prop} [DecidableRel H] {i A : ℕ} (hA : Encodes H (i + 1) A) (a b : Fin 10)
    (ha : a.val ≤ i) (hb : b.val ≤ i) :
    (pc10 (row A a &&& row A b) : ℤ) = ∑ v, if H a v ∧ H b v then 1 else 0 := by
  have hlt : row A a &&& row A b < 2 ^ 10 := Nat.and_lt_two_pow _ (by unfold row; omega)
  rw [pc10_eq _ (by simpa using hlt), sumN_fin]
  refine sum_congr rfl fun v _ => ?_
  rw [bitN_land, bitN_row _ _ _ v.isLt, bitN_row _ _ _ v.isLt, bitN_enc hA a v ha, bitN_enc hA b v hb]
  split_ifs <;> simp_all

variable {dP hP cP : ℕ}

theorem pairOkN_local (L : LocalH dP hP cP) (i : ℕ) (hi : i < 10) (A : ℕ) (hA : Encodes L.H (i + 1) A) :
    pairOkN dP cP i A = true := by
  rw [pairOkN, allN_iff]
  intro j hj
  obtain ⟨a, rfl⟩ : ∃ a : Fin 10, a.val = i := ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin 10, b.val = j := ⟨⟨j, by omega⟩, rfl⟩
  have hab : a ≠ b := fun h => by subst h; omega
  have hp := pc10_common hA a b le_rfl hj.le
  have hx := L.pair a b hab
  have hun : (L.X a ∪ L.X b).card ≤ 11 := by
    have := card_le_univ (L.X a ∪ L.X b); rwa [L.cardT] at this
  have hui := card_union_add_card_inter (L.X a) (L.X b)
  have hca := L.cross a
  have hcb := L.cross b
  have hda := L.dRange a
  have hdb := L.dRange b
  unfold bH at hx
  rw [← hp] at hx
  simp only [pairOne, forceN_eq, bitN_enc hA a b le_rfl]
  by_cases hr : L.H a b
  · simp only [hr, ↓reduceIte] at hx
    simp [hr]
    omega
  · simp only [hr, ↓reduceIte] at hx
    simp [hr]
    omega

theorem card_later : ∀ i < 10, ∀ v : Fin 10, i < v.val →
    (univ.filter fun w : Fin 10 => i < w.val ∧ w ≠ v).card = 8 - i := by decide +kernel

theorem degOkN_local (L : LocalH dP hP cP) (i R : ℕ) (hR : EncodesR L.H hP (i + 1) R) : degOkN i R = true := by
  rw [degOkN, allN_iff]
  intro j hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq]
  by_cases hij : i < j
  · obtain ⟨v, rfl⟩ : ∃ v : Fin 10, v.val = j := ⟨⟨j, hj⟩, rfl⟩
    have e := hR v hij
    have hsplit := card_filter_add_card_filter_not (s := univ.filter (L.H v ·)) (fun w : Fin 10 => w.val < i + 1)
    rw [filter_filter, filter_filter, L.deg v] at hsplit
    have hsub : (univ.filter fun w : Fin 10 => L.H v w ∧ ¬ w.val < i + 1) ⊆
        univ.filter fun w : Fin 10 => i < w.val ∧ w ≠ v := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨by omega, fun h => L.irrefl v (h ▸ hw.1)⟩
    have hle := card_le_card hsub
    rw [card_later i (by omega) v hij] at hle
    have e2 : (univ.filter fun w : Fin 10 => w.val < i + 1 ∧ L.H v w) =
        univ.filter fun w : Fin 10 => L.H v w ∧ w.val < i + 1 := by
      ext w; simp [and_comm]
    rw [e2] at e
    right; omega
  · left
    cases hb : i.blt j
    · rfl
    · exact absurd (by simpa [Nat.blt_eq] using hb) hij

theorem f2CheckF_local (L : LocalH dP hP cP) (i A : ℕ) (hA : Encodes L.H (i + 1) A) (I : ℕ) (hI : I < 1024) :
    f2CheckF dP cP i A I = false := by
  cases h : f2CheckF dP cP i A I
  · rfl
  exfalso
  refine f2CheckF_sound dP cP i A I hI L.cardT L.X L.dRange L.cross
    (fun v h => L.irrefl v ((hA v v).1 h).1)
    (fun v j h => (hA j v).2 ⟨L.symm _ _ ((hA v j).1 h).1, ((hA v j).1 h).2.symm⟩)
    (fun v j h => by
      have := ((hA v j).1 h).2
      simpa only [placed, mem_filter, mem_univ, true_and, Nat.lt_succ_iff] using this)
    (fun p hp => ?_) h
  rw [mem_offDiag] at hp
  refine (L.pair p.1 p.2 hp.2.2).trans
    (bH_le_bbar (placed i) (forced A) L.H _ (fun v j h => ((hA v j).1 h).1) (fun v j hpl hH => ?_) p.1 p.2)
  exact (hA v j).2 ⟨hH, by simpa only [placed, mem_filter, mem_univ, true_and, Nat.lt_succ_iff] using hpl⟩

theorem rowEnd_local (L : LocalH dP hP cP) (i : ℕ) (hi : i < 10) (A R : ℕ) (hA : Encodes L.H (i + 1) A)
    (hR : EncodesR L.H hP (i + 1) R) (next : ℕ → ℕ → ℕ → ℕ) (s : ℕ) :
    rowEnd dP cP next i A R s = next A R (s / 1024) := by
  unfold rowEnd
  rw [pairOkN_local L i hi A hA, degOkN_local L i R hR]
  simp only [Bool.and_self, Bool.cond_true, forceN_eq]
  rw [f2CheckF_local L i A hA _ (Nat.mod_lt _ (by norm_num))]
  simp

end LeapsInBounds.Proofs.BookRamsey4722.Gen
