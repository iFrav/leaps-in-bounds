module

public import LeapsInBounds.Proofs.BookRamsey4722.No7QPen

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7

open Finset

theorem bit_mk6 (b0 b1 b2 b3 b4 b5 : Bool) :
    No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 0 = b0 ∧ No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 1 = b1 ∧
    No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 2 = b2 ∧ No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 3 = b3 ∧
    No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 4 = b4 ∧ No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 5 = b5 ∧
    No7D.mk6 b0 b1 b2 b3 b4 b5 < 64 := by
  revert b0 b1 b2 b3 b4 b5; decide

@[simp] theorem mk6_0 (b0 b1 b2 b3 b4 b5 : Bool) : No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 0 = b0 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).1
@[simp] theorem mk6_1 (b0 b1 b2 b3 b4 b5 : Bool) : No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 1 = b1 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).2.1
@[simp] theorem mk6_2 (b0 b1 b2 b3 b4 b5 : Bool) : No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 2 = b2 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).2.2.1
@[simp] theorem mk6_3 (b0 b1 b2 b3 b4 b5 : Bool) : No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 3 = b3 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).2.2.2.1
@[simp] theorem mk6_4 (b0 b1 b2 b3 b4 b5 : Bool) : No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 4 = b4 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).2.2.2.2.1
@[simp] theorem mk6_5 (b0 b1 b2 b3 b4 b5 : Bool) : No7D.bit (No7D.mk6 b0 b1 b2 b3 b4 b5) 5 = b5 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).2.2.2.2.2.1
theorem mk6_lt (b0 b1 b2 b3 b4 b5 : Bool) : No7D.mk6 b0 b1 b2 b3 b4 b5 < 64 :=
  (bit_mk6 b0 b1 b2 b3 b4 b5).2.2.2.2.2.2

theorem toNat_dec (q : Prop) [Decidable q] : (decide q).toNat = if q then 1 else 0 := by
  by_cases h : q <;> simp [h]

theorem card_L (p : Fin 14 → Prop) [DecidablePred p] :
    (({8, 9, 10, 11, 12, 13} : Finset (Fin 14)).filter p).card =
      (decide (p 8)).toNat + (decide (p 9)).toNat + (decide (p 10)).toNat + (decide (p 11)).toNat +
        (decide (p 12)).toNat + (decide (p 13)).toNat := by
  rw [card_filter]
  simp only [sum_insert (show (8 : Fin 14) ∉ ({9, 10, 11, 12, 13} : Finset (Fin 14)) by decide),
    sum_insert (show (9 : Fin 14) ∉ ({10, 11, 12, 13} : Finset (Fin 14)) by decide),
    sum_insert (show (10 : Fin 14) ∉ ({11, 12, 13} : Finset (Fin 14)) by decide),
    sum_insert (show (11 : Fin 14) ∉ ({12, 13} : Finset (Fin 14)) by decide),
    sum_pair (show (12 : Fin 14) ≠ 13 by decide), toNat_dec]
  omega

theorem card_C (p : Fin 14 → Prop) [DecidablePred p] :
    (({0, 1, 5, 6, 7} : Finset (Fin 14)).filter p).card =
      (decide (p 0)).toNat + (decide (p 1)).toNat + (decide (p 5)).toNat + (decide (p 6)).toNat +
        (decide (p 7)).toNat := by
  rw [card_filter]
  simp only [sum_insert (show (0 : Fin 14) ∉ ({1, 5, 6, 7} : Finset (Fin 14)) by decide),
    sum_insert (show (1 : Fin 14) ∉ ({5, 6, 7} : Finset (Fin 14)) by decide),
    sum_insert (show (5 : Fin 14) ∉ ({6, 7} : Finset (Fin 14)) by decide),
    sum_pair (show (6 : Fin 14) ≠ 7 by decide), toNat_dec]
  omega

theorem fcard (τ : Equiv.Perm (Fin 14)) (s : Finset (Fin 14)) : (univ.filter fun v => τ v ∈ s).card = s.card := by
  have e : (univ.filter fun v => τ v ∈ s) = s.map τ.symm.toEmbedding := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨τ v, h, by simp⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  rw [e, card_map]

namespace Wit

def permT (W : Wit) (τ : Equiv.Perm (Fin 14)) : Wit where
  d := W.d
  A := W.A
  X := fun i => univ.filter fun w => τ w ∈ W.X i
  B := fun w => univ.filter fun v => τ v ∈ W.B (τ w)
  hd := W.hd
  hAsymm := W.hAsymm
  hAirr := W.hAirr
  hAcard := W.hAcard
  hX := fun i => by rw [fcard]; exact W.hX i
  hcol := fun w => by
    have e : (univ.filter fun i => w ∈ univ.filter fun w => τ w ∈ W.X i) = univ.filter fun i => τ w ∈ W.X i := by
      ext i; simp
    rw [e]; exact W.hcol (τ w)
  hBirr := fun w => by simp only [mem_filter, mem_univ, true_and]; exact W.hBirr _
  hBsymm := fun w v => by simp only [mem_filter, mem_univ, true_and]; exact W.hBsymm _ _
  hBcard := fun w => by rw [fcard]; exact W.hBcard _
  hST := fun i w => by
    have e1 : (univ.filter fun j => w ∈ univ.filter fun w => τ w ∈ W.X j) = univ.filter fun j => τ w ∈ W.X j := by
      ext j; simp
    have e2 : (univ.filter fun w => τ w ∈ W.X i) ∩ (univ.filter fun v => τ v ∈ W.B (τ w)) =
        univ.filter fun v => τ v ∈ W.X i ∩ W.B (τ w) := by
      ext v; simp
    have e3 : (w ∈ univ.filter fun w => τ w ∈ W.X i) ↔ τ w ∈ W.X i := by simp
    rw [e1, e2, fcard]
    simp only [e3]
    exact W.hST i (τ w)
  hTT := fun w v hwv => by
    have e1 : ∀ u, (univ.filter fun j => u ∈ univ.filter fun w => τ w ∈ W.X j) = univ.filter fun j => τ u ∈ W.X j :=
      fun u => by ext j; simp
    have e2 : (univ.filter fun u => τ u ∈ W.B (τ w)) ∩ (univ.filter fun u => τ u ∈ W.B (τ v)) =
        univ.filter fun u => τ u ∈ W.B (τ w) ∩ W.B (τ v) := by
      ext u; simp
    have e3 : (v ∈ univ.filter fun u => τ u ∈ W.B (τ w)) ↔ τ v ∈ W.B (τ w) := by simp
    rw [e1, e1, e2, fcard]
    simp only [e3]
    exact W.hTT (τ w) (τ v) (fun h => hwv (τ.injective h))
  hSS := fun i j hij => by
    have e : (univ.filter fun w => τ w ∈ W.X i) ∩ (univ.filter fun w => τ w ∈ W.X j) =
        univ.filter fun w => τ w ∈ W.X i ∩ W.X j := by
      ext w; simp
    rw [e, fcard]
    exact W.hSS i j hij

theorem relabel (W : Wit) (f : Fin 14 → Fin 14) (hf : Function.Injective f) (σ : Fin 7 → Fin 7)
    (hσ : Function.Injective σ) :
    ∃ W' : Wit, (∀ w v, v ∈ W'.B w ↔ f v ∈ W.B (f w)) ∧ ∀ w j, j ∈ W'.col w ↔ σ j ∈ W.col (f w) := by
  let τ : Equiv.Perm (Fin 14) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  let σ' : Equiv.Perm (Fin 7) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  refine ⟨(W.permT τ).perm σ', fun w v => ?_, fun w j => ?_⟩
  · simp [perm, permT, τ]
  · simp [perm, permT, mem_col, σ', τ]

end Wit

theorem mem_TGn (c : No7D.Code) (hax : c.ax < 64) (hay : c.ay < 64) (h5 : c.a5 < 64) (h6 : c.a6 < 64)
    (h7 : c.a7 < 64) (hiL : c.iL < 64) (he0 : c.e0 < 64) (he1 : c.e1 < 64) (he2 : c.e2 < 64) (he3 : c.e3 < 64)
    (he4 : c.e4 < 64) (he5 : c.e5 < 64)
    (k1 : (No7D.cnt6 c.ax == 3 && No7D.bit c.ax 0) = true)
    (k2 : (No7D.cnt6 c.ay == 3 && No7D.int6 c.ax c.ay == 0) = true)
    (k5 : No7D.c5ok c.a2 c.a5 = true) (k6 : No7D.c6ok c.a2 c.a5 c.a6 = true)
    (k7 : No7D.c7ok c.a2 c.a5 c.a6 c.a7 = true) (k4 : No7D.c4ok c.ax c.ay c.a5 c.a6 c.a7 c.iL = true)
    (l0 : No7D.eok c.iL 0 c.e0 = true)
    (l1 : (No7D.eok c.iL 1 c.e1 && No7D.bit c.e1 0 == No7D.bit c.e0 1) = true)
    (l2 : (No7D.eok c.iL 2 c.e2 && No7D.bit c.e2 0 == No7D.bit c.e0 2 && No7D.bit c.e2 1 == No7D.bit c.e1 2) = true)
    (l3 : (No7D.eok c.iL 3 c.e3 && No7D.bit c.e3 0 == No7D.bit c.e0 3 && No7D.bit c.e3 1 == No7D.bit c.e1 3 &&
      No7D.bit c.e3 2 == No7D.bit c.e2 3) = true)
    (l4 : (No7D.eok c.iL 4 c.e4 && No7D.bit c.e4 0 == No7D.bit c.e0 4 && No7D.bit c.e4 1 == No7D.bit c.e1 4 &&
      No7D.bit c.e4 2 == No7D.bit c.e2 4 && No7D.bit c.e4 3 == No7D.bit c.e3 4) = true)
    (l5 : (No7D.eok c.iL 5 c.e5 && No7D.bit c.e5 0 == No7D.bit c.e0 5 && No7D.bit c.e5 1 == No7D.bit c.e1 5 &&
      No7D.bit c.e5 2 == No7D.bit c.e2 5 && No7D.bit c.e5 3 == No7D.bit c.e3 5 &&
      No7D.bit c.e5 4 == No7D.bit c.e4 5) = true) :
    c ∈ No7D.TGn := by
  refine List.mem_flatMap.2 ⟨c.a2, by cases c.a2 <;> simp, ?_⟩
  refine List.mem_flatMap.2 ⟨c.ax, List.mem_filter.2 ⟨List.mem_range.2 hax, k1⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.ay, List.mem_filter.2 ⟨List.mem_range.2 hay, k2⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.a5, List.mem_filter.2 ⟨List.mem_range.2 h5, k5⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.a6, List.mem_filter.2 ⟨List.mem_range.2 h6, k6⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.a7, List.mem_filter.2 ⟨List.mem_range.2 h7, k7⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.iL, List.mem_filter.2 ⟨List.mem_range.2 hiL, k4⟩, ?_⟩
  refine List.mem_map.2 ⟨⟨c.e0, c.e1, c.e2, c.e3, c.e4, c.e5⟩, ?_, rfl⟩
  refine List.mem_flatMap.2 ⟨c.e0, List.mem_filter.2 ⟨List.mem_range.2 he0, l0⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.e1, List.mem_filter.2 ⟨List.mem_range.2 he1, l1⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.e2, List.mem_filter.2 ⟨List.mem_range.2 he2, l2⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.e3, List.mem_filter.2 ⟨List.mem_range.2 he3, l3⟩, ?_⟩
  refine List.mem_flatMap.2 ⟨c.e4, List.mem_filter.2 ⟨List.mem_range.2 he4, l4⟩, ?_⟩
  exact List.mem_map.2 ⟨c.e5, List.mem_filter.2 ⟨List.mem_range.2 he5, l5⟩, rfl⟩

namespace Wit

variable (W : Wit)

def rowL (w : Fin 14) : ℕ :=
  No7D.mk6 (decide ((8 : Fin 14) ∈ W.B w)) (decide ((9 : Fin 14) ∈ W.B w)) (decide ((10 : Fin 14) ∈ W.B w))
    (decide ((11 : Fin 14) ∈ W.B w)) (decide ((12 : Fin 14) ∈ W.B w)) (decide ((13 : Fin 14) ∈ W.B w))

def iRow : ℕ :=
  No7D.mk6 (decide ((0 : Fin 7) ∈ W.col 8)) (decide ((0 : Fin 7) ∈ W.col 9)) (decide ((0 : Fin 7) ∈ W.col 10))
    (decide ((0 : Fin 7) ∈ W.col 11)) (decide ((0 : Fin 7) ∈ W.col 12)) (decide ((0 : Fin 7) ∈ W.col 13))

def codeOf : No7D.Code where
  a2 := decide ((6 : Fin 14) ∈ W.B 5)
  ax := W.rowL 0
  ay := W.rowL 1
  a5 := W.rowL 5
  a6 := W.rowL 6
  a7 := W.rowL 7
  iL := W.iRow
  e0 := W.rowL 8
  e1 := W.rowL 9
  e2 := W.rowL 10
  e3 := W.rowL 11
  e4 := W.rowL 12
  e5 := W.rowL 13

def NFn : Prop :=
  ∃ c ∈ No7D.TGn, (∀ w v : Fin 14, v ∈ W.B w ↔ No7D.Phi c w v = true) ∧
    W.col 2 = {0, 1, 2} ∧ W.col 3 = {0, 3, 4} ∧ W.col 4 = {0, 5, 6} ∧
    ∀ w : Fin 14, ((0 : Fin 7) ∈ W.col w ↔ No7D.Psi c w = true)

structure Std : Prop where
  hxy : (1 : Fin 14) ∈ W.B 0
  hd : W.col 0 ∩ W.col 1 = ∅
  hi : (0 : Fin 7) ∉ W.col 0 ∧ (0 : Fin 7) ∉ W.col 1
  hP : W.pagesOf 0 1 = {2, 3, 4}
  hC : W.cOf 0 1 = {0, 1, 5, 6, 7}
  hL : (8 : Fin 14) ∈ W.B 2 ∧ (9 : Fin 14) ∈ W.B 2 ∧ (10 : Fin 14) ∈ W.B 3 ∧ (11 : Fin 14) ∈ W.B 3 ∧
    (12 : Fin 14) ∈ W.B 4 ∧ (13 : Fin 14) ∈ W.B 4
  hS : W.col 2 = {0, 1, 2} ∧ W.col 3 = {0, 3, 4} ∧ W.col 4 = {0, 5, 6}
  h57 : (7 : Fin 14) ∉ W.B 5
  h67 : (7 : Fin 14) ∉ W.B 6
  hx8 : (8 : Fin 14) ∈ W.B 0
  htie : ((6 : Fin 14) ∈ W.B 5 ∧ (8 : Fin 14) ∈ W.B 5 ∧ (8 : Fin 14) ∉ W.B 7 ∧
      ((9 : Fin 14) ∉ W.B 7 ∨ (10 : Fin 14) ∉ W.B 7)) ∨
    ((6 : Fin 14) ∉ W.B 5 ∧ (8 : Fin 14) ∉ W.B 5 ∧ ((9 : Fin 14) ∈ W.B 5 → (9 : Fin 14) ∉ W.B 6) ∧
      ((9 : Fin 14) ∉ W.B 5 → (10 : Fin 14) ∉ W.B 6))

theorem cnt_rowL (w : Fin 14) :
    No7D.cnt6 (W.rowL w) = (({8, 9, 10, 11, 12, 13} : Finset (Fin 14)).filter fun l => l ∈ W.B w).card := by
  rw [card_L]; simp [No7D.cnt6, rowL]

theorem int_rowL (w u : Fin 14) :
    No7D.int6 (W.rowL w) (W.rowL u) =
      (({8, 9, 10, 11, 12, 13} : Finset (Fin 14)).filter fun l => l ∈ W.B w ∧ l ∈ W.B u).card := by
  rw [card_L]; simp [No7D.int6, rowL, Bool.decide_and]

theorem rowL_lt (w : Fin 14) : W.rowL w < 64 := mk6_lt _ _ _ _ _ _

end Wit

namespace Wit

variable (W : Wit)

theorem std_facts (h : W.Std) :
    W.lOf 0 1 = {8, 9, 10, 11, 12, 13} ∧
    (∀ p ∈ ({2, 3, 4} : Finset (Fin 14)), ∀ q ∈ ({2, 3, 4} : Finset (Fin 14)), q ∉ W.B p) ∧
    (∀ p ∈ ({2, 3, 4} : Finset (Fin 14)), ∀ c ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)), c ∈ W.B p ∧ p ∈ W.B c) ∧
    (∀ z ∈ ({5, 6, 7} : Finset (Fin 14)), z ∉ W.B 0 ∧ z ∉ W.B 1 ∧ (0 : Fin 14) ∉ W.B z ∧ (1 : Fin 14) ∉ W.B z) ∧
    (∀ p ∈ ({2, 3, 4} : Finset (Fin 14)), ∀ l ∈ ({8, 9, 10, 11, 12, 13} : Finset (Fin 14)),
      (l ∈ W.B p ↔ ((l : ℕ) - 8) / 2 + 2 = p) ∧ (p ∈ W.B l ↔ ((l : ℕ) - 8) / 2 + 2 = p)) := by
  have hL : W.lOf 0 1 = {8, 9, 10, 11, 12, 13} := by
    ext v; rw [mem_lOf, h.hP, h.hC]; fin_cases v <;> simp
  obtain ⟨-, -, -, hPind, hCP, -, hone, -⟩ := W.frame h.hxy h.hd
  simp only [h.hP, h.hC, hL] at hPind hCP hone
  refine ⟨hL, hPind, fun p hp c hc => ⟨hCP p hp c hc, W.bs (hCP p hp c hc)⟩, fun z hz => ?_, fun p hp l hl => ?_⟩
  · have h1 : z ∈ W.cOf 0 1 := by
      rw [h.hC]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
    rcases W.mem_cOf.1 h1 with e | e | e
    · subst e; simp at hz
    · subst e; simp at hz
    · exact ⟨e.1, e.2, fun h' => e.1 (W.bs h'), fun h' => e.2 (W.bs h')⟩
  · have uniq : ∀ q ∈ ({2, 3, 4} : Finset (Fin 14)), ∀ q' ∈ ({2, 3, 4} : Finset (Fin 14)), l ∈ W.B q → l ∈ W.B q' →
        q = q' := fun q hq q' hq' h1 h2 =>
      card_le_one.1 (hone l hl).le q (mem_filter.2 ⟨hq, h1⟩) q' (mem_filter.2 ⟨hq', h2⟩)
    have key : l ∈ W.B p ↔ ((l : ℕ) - 8) / 2 + 2 = p := by
      obtain ⟨h8, h9, h10, h11, h12, h13⟩ := h.hL
      simp only [mem_insert, mem_singleton] at hp hl
      rcases hp with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first
        | assumption
        | (intro h'; first
            | exact absurd (uniq _ (by simp) _ (by simp) h' h8) (by decide)
            | exact absurd (uniq _ (by simp) _ (by simp) h' h9) (by decide)
            | exact absurd (uniq _ (by simp) _ (by simp) h' h10) (by decide)
            | exact absurd (uniq _ (by simp) _ (by simp) h' h11) (by decide)
            | exact absurd (uniq _ (by simp) _ (by simp) h' h12) (by decide)
            | exact absurd (uniq _ (by simp) _ (by simp) h' h13) (by decide))
    exact ⟨key, (W.hBsymm l p).trans key⟩

end Wit

namespace Wit

variable (W : Wit)

theorem phi_row0 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 0 ↔ No7D.Phi W.codeOf 0 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, h.hxy, (hCP 2 (by decide) 0 (by decide)).2, (hCP 3 (by decide) 0 (by decide)).2, (hCP 4 (by decide) 0 (by decide)).2, (hxyC 5 (by decide)).1, (hxyC 6 (by decide)).1, (hxyC 7 (by decide)).1] <;> try decide

theorem phi_row1 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 1 ↔ No7D.Phi W.codeOf 1 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.bs h.hxy, (hCP 2 (by decide) 1 (by decide)).2, (hCP 3 (by decide) 1 (by decide)).2, (hCP 4 (by decide) 1 (by decide)).2, (hxyC 5 (by decide)).2.1, (hxyC 6 (by decide)).2.1, (hxyC 7 (by decide)).2.1] <;> try decide

theorem phi_row2 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 2 ↔ No7D.Phi W.codeOf 2 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, (hCP 2 (by decide) 0 (by decide)).1, (hCP 2 (by decide) 1 (by decide)).1, (hCP 2 (by decide) 5 (by decide)).1, (hCP 2 (by decide) 6 (by decide)).1, (hCP 2 (by decide) 7 (by decide)).1, hPind 2 (by decide) 2 (by decide), hPind 2 (by decide) 3 (by decide), hPind 2 (by decide) 4 (by decide), (hPL 2 (by decide) 8 (by decide)).1, (hPL 2 (by decide) 9 (by decide)).1, (hPL 2 (by decide) 10 (by decide)).1, (hPL 2 (by decide) 11 (by decide)).1, (hPL 2 (by decide) 12 (by decide)).1, (hPL 2 (by decide) 13 (by decide)).1] <;> try decide

theorem phi_row3 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 3 ↔ No7D.Phi W.codeOf 3 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, (hCP 3 (by decide) 0 (by decide)).1, (hCP 3 (by decide) 1 (by decide)).1, (hCP 3 (by decide) 5 (by decide)).1, (hCP 3 (by decide) 6 (by decide)).1, (hCP 3 (by decide) 7 (by decide)).1, hPind 3 (by decide) 2 (by decide), hPind 3 (by decide) 3 (by decide), hPind 3 (by decide) 4 (by decide), (hPL 3 (by decide) 8 (by decide)).1, (hPL 3 (by decide) 9 (by decide)).1, (hPL 3 (by decide) 10 (by decide)).1, (hPL 3 (by decide) 11 (by decide)).1, (hPL 3 (by decide) 12 (by decide)).1, (hPL 3 (by decide) 13 (by decide)).1] <;> try decide

theorem phi_row4 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 4 ↔ No7D.Phi W.codeOf 4 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, (hCP 4 (by decide) 0 (by decide)).1, (hCP 4 (by decide) 1 (by decide)).1, (hCP 4 (by decide) 5 (by decide)).1, (hCP 4 (by decide) 6 (by decide)).1, (hCP 4 (by decide) 7 (by decide)).1, hPind 4 (by decide) 2 (by decide), hPind 4 (by decide) 3 (by decide), hPind 4 (by decide) 4 (by decide), (hPL 4 (by decide) 8 (by decide)).1, (hPL 4 (by decide) 9 (by decide)).1, (hPL 4 (by decide) 10 (by decide)).1, (hPL 4 (by decide) 11 (by decide)).1, (hPL 4 (by decide) 12 (by decide)).1, (hPL 4 (by decide) 13 (by decide)).1] <;> try decide

theorem phi_row5 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 5 ↔ No7D.Phi W.codeOf 5 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  by_cases h56 : (6 : Fin 14) ∈ W.B 5
  · have h65 : (5 : Fin 14) ∈ W.B 6 := W.bs h56
    intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, h56, h65, (hxyC 5 (by decide)).2.2.1, (hxyC 5 (by decide)).2.2.2, (hCP 2 (by decide) 5 (by decide)).2, (hCP 3 (by decide) 5 (by decide)).2, (hCP 4 (by decide) 5 (by decide)).2, h.h57] <;> try decide
  · have h65 : (5 : Fin 14) ∉ W.B 6 := fun h' => h56 (W.bs h')
    intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, h56, h65, (hxyC 5 (by decide)).2.2.1, (hxyC 5 (by decide)).2.2.2, (hCP 2 (by decide) 5 (by decide)).2, (hCP 3 (by decide) 5 (by decide)).2, (hCP 4 (by decide) 5 (by decide)).2, h.h57] <;> try decide

theorem phi_row6 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 6 ↔ No7D.Phi W.codeOf 6 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  by_cases h56 : (6 : Fin 14) ∈ W.B 5
  · have h65 : (5 : Fin 14) ∈ W.B 6 := W.bs h56
    intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, h56, h65, (hxyC 6 (by decide)).2.2.1, (hxyC 6 (by decide)).2.2.2, (hCP 2 (by decide) 6 (by decide)).2, (hCP 3 (by decide) 6 (by decide)).2, (hCP 4 (by decide) 6 (by decide)).2, h.h67] <;> try decide
  · have h65 : (5 : Fin 14) ∉ W.B 6 := fun h' => h56 (W.bs h')
    intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, h56, h65, (hxyC 6 (by decide)).2.2.1, (hxyC 6 (by decide)).2.2.2, (hCP 2 (by decide) 6 (by decide)).2, (hCP 3 (by decide) 6 (by decide)).2, (hCP 4 (by decide) 6 (by decide)).2, h.h67] <;> try decide

theorem phi_row7 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 7 ↔ No7D.Phi W.codeOf 7 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  have h75 : (5 : Fin 14) ∉ W.B 7 := fun h' => h.h57 (W.bs h')
  have h76 : (6 : Fin 14) ∉ W.B 7 := fun h' => h.h67 (W.bs h')
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, (hxyC 7 (by decide)).2.2.1, (hxyC 7 (by decide)).2.2.2, (hCP 2 (by decide) 7 (by decide)).2, (hCP 3 (by decide) 7 (by decide)).2, (hCP 4 (by decide) 7 (by decide)).2, h75, h76] <;> try decide

theorem phi_row8 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 8 ↔ No7D.Phi W.codeOf 8 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.hBsymm 8 0, W.hBsymm 8 1, W.hBsymm 8 5, W.hBsymm 8 6, W.hBsymm 8 7, (hPL 2 (by decide) 8 (by decide)).2, (hPL 3 (by decide) 8 (by decide)).2, (hPL 4 (by decide) 8 (by decide)).2] <;> try decide

theorem phi_row9 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 9 ↔ No7D.Phi W.codeOf 9 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.hBsymm 9 0, W.hBsymm 9 1, W.hBsymm 9 5, W.hBsymm 9 6, W.hBsymm 9 7, (hPL 2 (by decide) 9 (by decide)).2, (hPL 3 (by decide) 9 (by decide)).2, (hPL 4 (by decide) 9 (by decide)).2] <;> try decide

theorem phi_row10 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 10 ↔ No7D.Phi W.codeOf 10 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.hBsymm 10 0, W.hBsymm 10 1, W.hBsymm 10 5, W.hBsymm 10 6, W.hBsymm 10 7, (hPL 2 (by decide) 10 (by decide)).2, (hPL 3 (by decide) 10 (by decide)).2, (hPL 4 (by decide) 10 (by decide)).2] <;> try decide

theorem phi_row11 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 11 ↔ No7D.Phi W.codeOf 11 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.hBsymm 11 0, W.hBsymm 11 1, W.hBsymm 11 5, W.hBsymm 11 6, W.hBsymm 11 7, (hPL 2 (by decide) 11 (by decide)).2, (hPL 3 (by decide) 11 (by decide)).2, (hPL 4 (by decide) 11 (by decide)).2] <;> try decide

theorem phi_row12 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 12 ↔ No7D.Phi W.codeOf 12 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.hBsymm 12 0, W.hBsymm 12 1, W.hBsymm 12 5, W.hBsymm 12 6, W.hBsymm 12 7, (hPL 2 (by decide) 12 (by decide)).2, (hPL 3 (by decide) 12 (by decide)).2, (hPL 4 (by decide) 12 (by decide)).2] <;> try decide

theorem phi_row13 (h : W.Std) : ∀ v : Fin 14, v ∈ W.B 13 ↔ No7D.Phi W.codeOf 13 v = true := by
  obtain ⟨-, hPind, hCP, hxyC, hPL⟩ := W.std_facts h
  intro v; fin_cases v <;> simp [No7D.Phi, No7D.baseRow, No7D.crow, No7D.lrow, codeOf, rowL, W.hBirr, W.hBsymm 13 0, W.hBsymm 13 1, W.hBsymm 13 5, W.hBsymm 13 6, W.hBsymm 13 7, (hPL 2 (by decide) 13 (by decide)).2, (hPL 3 (by decide) 13 (by decide)).2, (hPL 4 (by decide) 13 (by decide)).2] <;> try decide

theorem std_phi (h : W.Std) : ∀ w v : Fin 14, v ∈ W.B w ↔ No7D.Phi W.codeOf w v = true := by
  intro w
  fin_cases w
  exacts [W.phi_row0 h, W.phi_row1 h, W.phi_row2 h, W.phi_row3 h, W.phi_row4 h, W.phi_row5 h, W.phi_row6 h,
    W.phi_row7 h, W.phi_row8 h, W.phi_row9 h, W.phi_row10 h, W.phi_row11 h, W.phi_row12 h, W.phi_row13 h]

end Wit

namespace Wit

variable (W : Wit)

theorem std_nf (h : W.Std) : W.NFn := by
  obtain ⟨hL, -, -, hxyC, -⟩ := W.std_facts h
  have hi := h.hi
  obtain ⟨-, g2, g3, g4⟩ := W.c_graph h.hxy h.hd hi
  obtain ⟨t1, t2, t3⟩ := W.l_tight h.hxy h.hd hi
  simp only [h.hP, h.hC, hL] at g2 g3 g4 t1 t2 t3
  obtain ⟨h8, h9, h10, h11, h12, h13⟩ := h.hL
  have hC0 : (0 : Fin 14) ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)) := by simp
  have hC1 : (1 : Fin 14) ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)) := by simp
  have hC5 : (5 : Fin 14) ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)) := by simp
  have hC6 : (6 : Fin 14) ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)) := by simp
  have hC7 : (7 : Fin 14) ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)) := by simp
  have hP2 : (2 : Fin 14) ∈ ({2, 3, 4} : Finset (Fin 14)) := by simp
  have hP3 : (3 : Fin 14) ∈ ({2, 3, 4} : Finset (Fin 14)) := by simp
  have hP4 : (4 : Fin 14) ∈ ({2, 3, 4} : Finset (Fin 14)) := by simp
  have hsymLL : ∀ l ∈ ({8, 9, 10, 11, 12, 13} : Finset (Fin 14)), ∀ l' ∈ ({8, 9, 10, 11, 12, 13} : Finset (Fin 14)),
      l < l' → (l ∈ W.B l' ↔ l' ∈ W.B l) := fun l _ l' _ _ => W.hBsymm l' l
  have e01 := g2 0 hC0 1 hC1 h.hxy
  have e10 := g2 1 hC1 0 hC0 (W.bs h.hxy)
  have iso7 : ∀ d ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)), d ∉ W.B 7 := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact (hxyC 7 (by simp)).2.2.1
    · exact (hxyC 7 (by simp)).2.2.2
    · exact fun h' => h.h57 (W.bs h')
    · exact fun h' => h.h67 (W.bs h')
    · exact W.hBirr 7
  have i7 := g3 7 hC7 iso7
  have k1 : (No7D.cnt6 W.codeOf.ax == 3 && No7D.bit W.codeOf.ax 0) = true := by
    simp only [codeOf]; rw [W.cnt_rowL, e01.2.2.1]; simp [rowL, h.hx8]
  have k2 : (No7D.cnt6 W.codeOf.ay == 3 && No7D.int6 W.codeOf.ax W.codeOf.ay == 0) = true := by
    simp only [codeOf]; rw [W.cnt_rowL, e10.2.2.1, W.int_rowL, e01.2.2.2]; simp
  have k4 : No7D.c4ok W.codeOf.ax W.codeOf.ay W.codeOf.a5 W.codeOf.a6 W.codeOf.a7 W.codeOf.iL = true := by
    have a8 := t1 8 (by simp)
    have a9 := t1 9 (by simp)
    have a10 := t1 10 (by simp)
    have a11 := t1 11 (by simp)
    have a12 := t1 12 (by simp)
    have a13 := t1 13 (by simp)
    rw [card_C] at a8 a9 a10 a11 a12 a13
    simp only [toNat_dec] at a8 a9 a10 a11 a12 a13
    simp only [No7D.c4ok, No7D.c4k, codeOf, rowL, iRow, mk6_0, mk6_1, mk6_2, mk6_3, mk6_4, mk6_5, Bool.and_eq_true,
      beq_iff_eq, toNat_dec]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
  have l0 : No7D.eok W.codeOf.iL 0 W.codeOf.e0 = true := by
    simp only [codeOf, No7D.eok]; rw [W.cnt_rowL, t2 8 (by simp)]
    simp [rowL, iRow, W.hBirr, t3 8 (by simp) 9 (by simp) 2 hP2 h8 h9, toNat_dec]
  have l1 : (No7D.eok W.codeOf.iL 1 W.codeOf.e1 && No7D.bit W.codeOf.e1 0 == No7D.bit W.codeOf.e0 1) = true := by
    simp only [codeOf, No7D.eok]; rw [W.cnt_rowL, t2 9 (by simp)]
    simp [rowL, iRow, W.hBirr, t3 8 (by simp) 9 (by simp) 2 hP2 h8 h9, toNat_dec, hsymLL]
  have l2 : (No7D.eok W.codeOf.iL 2 W.codeOf.e2 && No7D.bit W.codeOf.e2 0 == No7D.bit W.codeOf.e0 2 &&
      No7D.bit W.codeOf.e2 1 == No7D.bit W.codeOf.e1 2) = true := by
    simp only [codeOf, No7D.eok]; rw [W.cnt_rowL, t2 10 (by simp)]
    simp [rowL, iRow, W.hBirr, t3 10 (by simp) 11 (by simp) 3 hP3 h10 h11, toNat_dec, hsymLL]
  have l3 : (No7D.eok W.codeOf.iL 3 W.codeOf.e3 && No7D.bit W.codeOf.e3 0 == No7D.bit W.codeOf.e0 3 &&
      No7D.bit W.codeOf.e3 1 == No7D.bit W.codeOf.e1 3 && No7D.bit W.codeOf.e3 2 == No7D.bit W.codeOf.e2 3) = true := by
    simp only [codeOf, No7D.eok]; rw [W.cnt_rowL, t2 11 (by simp)]
    simp [rowL, iRow, W.hBirr, t3 10 (by simp) 11 (by simp) 3 hP3 h10 h11, toNat_dec, hsymLL]
  have l4 : (No7D.eok W.codeOf.iL 4 W.codeOf.e4 && No7D.bit W.codeOf.e4 0 == No7D.bit W.codeOf.e0 4 &&
      No7D.bit W.codeOf.e4 1 == No7D.bit W.codeOf.e1 4 && No7D.bit W.codeOf.e4 2 == No7D.bit W.codeOf.e2 4 &&
      No7D.bit W.codeOf.e4 3 == No7D.bit W.codeOf.e3 4) = true := by
    simp only [codeOf, No7D.eok]; rw [W.cnt_rowL, t2 12 (by simp)]
    simp [rowL, iRow, W.hBirr, t3 12 (by simp) 13 (by simp) 4 hP4 h12 h13, toNat_dec, hsymLL]
  have l5 : (No7D.eok W.codeOf.iL 5 W.codeOf.e5 && No7D.bit W.codeOf.e5 0 == No7D.bit W.codeOf.e0 5 &&
      No7D.bit W.codeOf.e5 1 == No7D.bit W.codeOf.e1 5 && No7D.bit W.codeOf.e5 2 == No7D.bit W.codeOf.e2 5 &&
      No7D.bit W.codeOf.e5 3 == No7D.bit W.codeOf.e3 5 && No7D.bit W.codeOf.e5 4 == No7D.bit W.codeOf.e4 5) = true := by
    simp only [codeOf, No7D.eok]; rw [W.cnt_rowL, t2 13 (by simp)]
    simp [rowL, iRow, W.hBirr, t3 12 (by simp) 13 (by simp) 4 hP4 h12 h13, toNat_dec, hsymLL]
  have mem := mem_TGn W.codeOf (W.rowL_lt 0) (W.rowL_lt 1) (W.rowL_lt 5) (W.rowL_lt 6) (W.rowL_lt 7)
    (mk6_lt _ _ _ _ _ _) (W.rowL_lt 8) (W.rowL_lt 9) (W.rowL_lt 10) (W.rowL_lt 11) (W.rowL_lt 12) (W.rowL_lt 13) k1 k2
  rcases h.htie with ⟨h56, h85, h87, h97⟩ | ⟨h56, h85, t95, t96⟩
  · have e56 := g2 5 hC5 6 hC6 h56
    have e65 := g2 6 hC6 5 hC5 (W.bs h56)
    have k5 : No7D.c5ok W.codeOf.a2 W.codeOf.a5 = true := by
      simp only [codeOf, No7D.c5ok, h56, decide_true, ↓reduceIte]; rw [W.cnt_rowL, e56.2.2.1]; simp [rowL, h85]
    have k6 : No7D.c6ok W.codeOf.a2 W.codeOf.a5 W.codeOf.a6 = true := by
      simp only [codeOf, No7D.c6ok, h56, decide_true, ↓reduceIte]
      rw [W.cnt_rowL, e65.2.2.1, W.int_rowL, e56.2.2.2]; simp
    have k7 : No7D.c7ok W.codeOf.a2 W.codeOf.a5 W.codeOf.a6 W.codeOf.a7 = true := by
      simp only [codeOf, No7D.c7ok, h56, decide_true, ↓reduceIte]
      rw [W.cnt_rowL, i7.2]
      rcases h97 with h97 | h97 <;> simp [rowL, h87, h97]
    refine ⟨W.codeOf, mem k5 k6 k7 k4 l0 l1 l2 l3 l4 l5, W.std_phi h, h.hS.1, h.hS.2.1, h.hS.2.2, ?_⟩
    intro w
    fin_cases w <;> simp [No7D.Psi, codeOf, iRow, h56, hi.1, hi.2, h.hS.1, h.hS.2.1, h.hS.2.2, e56.2.1, e65.2.1,
      i7.1] <;> try decide
  · have iso5 : ∀ d ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)), d ∉ W.B 5 := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact (hxyC 5 (by simp)).2.2.1
      · exact (hxyC 5 (by simp)).2.2.2
      · exact W.hBirr 5
      · exact h56
      · exact h.h57
    have iso6 : ∀ d ∈ ({0, 1, 5, 6, 7} : Finset (Fin 14)), d ∉ W.B 6 := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact (hxyC 6 (by simp)).2.2.1
      · exact (hxyC 6 (by simp)).2.2.2
      · exact fun h' => h56 (W.bs h')
      · exact W.hBirr 6
      · exact h.h67
    have i5 := g3 5 hC5 iso5
    have i6 := g3 6 hC6 iso6
    have k5 : No7D.c5ok W.codeOf.a2 W.codeOf.a5 = true := by
      simp only [codeOf, No7D.c5ok, h56, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [W.cnt_rowL, i5.2]; simp [rowL, h85]
    have k6 : No7D.c6ok W.codeOf.a2 W.codeOf.a5 W.codeOf.a6 = true := by
      simp only [codeOf, No7D.c6ok, h56, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [W.cnt_rowL, i6.2, W.int_rowL, g4 5 hC5 6 hC6 (by decide) iso5 iso6]
      by_cases h95 : (9 : Fin 14) ∈ W.B 5
      · simp [rowL, h95, t95 h95]
      · simp [rowL, h95, t96 h95]
    have k7 : No7D.c7ok W.codeOf.a2 W.codeOf.a5 W.codeOf.a6 W.codeOf.a7 = true := by
      simp only [codeOf, No7D.c7ok, h56, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [W.cnt_rowL, i7.2, W.int_rowL, g4 5 hC5 7 hC7 (by decide) iso5 iso7, W.int_rowL,
        g4 6 hC6 7 hC7 (by decide) iso6 iso7]
      simp
    refine ⟨W.codeOf, mem k5 k6 k7 k4 l0 l1 l2 l3 l4 l5, W.std_phi h, h.hS.1, h.hS.2.1, h.hS.2.2, ?_⟩
    intro w
    fin_cases w <;> simp [No7D.Psi, codeOf, iRow, h56, hi.1, hi.2, h.hS.1, h.hS.2.1, h.hS.2.2, i5.1, i6.1,
      i7.1] <;> try decide

end Wit

namespace Wit

variable (W : Wit)

def LabFacts (f : Fin 14 → Fin 14) (σ : Fin 7 → Fin 7) : Prop :=
  f 1 ∈ W.B (f 0) ∧ W.col (f 0) ∩ W.col (f 1) = ∅ ∧ σ 0 ∉ W.col (f 0) ∧ σ 0 ∉ W.col (f 1) ∧
  W.pagesOf (f 0) (f 1) = {f 2, f 3, f 4} ∧ W.cOf (f 0) (f 1) = {f 0, f 1, f 5, f 6, f 7} ∧
  (f 8 ∈ W.B (f 2) ∧ f 9 ∈ W.B (f 2) ∧ f 10 ∈ W.B (f 3) ∧ f 11 ∈ W.B (f 3) ∧ f 12 ∈ W.B (f 4) ∧
    f 13 ∈ W.B (f 4)) ∧
  (W.col (f 2) = {σ 0, σ 1, σ 2} ∧ W.col (f 3) = {σ 0, σ 3, σ 4} ∧ W.col (f 4) = {σ 0, σ 5, σ 6}) ∧
  f 7 ∉ W.B (f 5) ∧ f 7 ∉ W.B (f 6) ∧ f 8 ∈ W.B (f 0) ∧
  ((f 6 ∈ W.B (f 5) ∧ f 8 ∈ W.B (f 5) ∧ f 8 ∉ W.B (f 7) ∧ (f 9 ∉ W.B (f 7) ∨ f 10 ∉ W.B (f 7))) ∨
    (f 6 ∉ W.B (f 5) ∧ f 8 ∉ W.B (f 5) ∧ (f 9 ∈ W.B (f 5) → f 9 ∉ W.B (f 6)) ∧
      (f 9 ∉ W.B (f 5) → f 10 ∉ W.B (f 6))))

theorem std_of_lab {f : Fin 14 → Fin 14} {σ : Fin 7 → Fin 7} (hf : Function.Injective f)
    (hσ : Function.Injective σ) (h : W.LabFacts f σ) : ∃ W' : Wit, W'.Std := by
  obtain ⟨W', hB, hc⟩ := W.relabel f hf σ hσ
  obtain ⟨hxy, hd, hi0, hi1, hP, hC, hL, hS, h57, h67, hx8, htie⟩ := h
  have nB : ∀ w v, v ∉ W'.B w ↔ f v ∉ W.B (f w) := fun w v => not_congr (hB w v)
  have std_hd : W'.col 0 ∩ W'.col 1 = ∅ := by
    ext j
    simp only [mem_inter, hc, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    exact (eq_empty_iff_forall_notMem.1 hd) (σ j) (mem_inter.2 ⟨h1, h2⟩)
  have std_hP : W'.pagesOf 0 1 = {2, 3, 4} := by
    ext v
    rw [W'.mem_pages, hB, hB, ← W.mem_pages, hP]
    simp [hf.eq_iff]
  have std_hC : W'.cOf 0 1 = {0, 1, 5, 6, 7} := by
    ext v
    rw [W'.mem_cOf, hB, hB]
    have e := W.mem_cOf (x := f 0) (y := f 1) (v := f v)
    rw [hC] at e
    simp only [mem_insert, mem_singleton, hf.eq_iff] at e ⊢
    exact e.symm
  have std_hS : W'.col 2 = {0, 1, 2} ∧ W'.col 3 = {0, 3, 4} ∧ W'.col 4 = {0, 5, 6} := by
    refine ⟨?_, ?_, ?_⟩ <;> ext j <;> rw [hc] <;> simp [hS.1, hS.2.1, hS.2.2, hσ.eq_iff]
  have std_tie : ((6 : Fin 14) ∈ W'.B 5 ∧ (8 : Fin 14) ∈ W'.B 5 ∧ (8 : Fin 14) ∉ W'.B 7 ∧
      ((9 : Fin 14) ∉ W'.B 7 ∨ (10 : Fin 14) ∉ W'.B 7)) ∨
    ((6 : Fin 14) ∉ W'.B 5 ∧ (8 : Fin 14) ∉ W'.B 5 ∧ ((9 : Fin 14) ∈ W'.B 5 → (9 : Fin 14) ∉ W'.B 6) ∧
      ((9 : Fin 14) ∉ W'.B 5 → (10 : Fin 14) ∉ W'.B 6)) := by
    simp only [hB]; exact htie
  have std_hi : (0 : Fin 7) ∉ W'.col 0 ∧ (0 : Fin 7) ∉ W'.col 1 := by rw [hc, hc]; exact ⟨hi0, hi1⟩
  exact ⟨W', ⟨(hB 0 1).2 hxy, std_hd, std_hi, std_hP, std_hC,
    ⟨(hB 2 8).2 hL.1, (hB 2 9).2 hL.2.1, (hB 3 10).2 hL.2.2.1, (hB 3 11).2 hL.2.2.2.1,
      (hB 4 12).2 hL.2.2.2.2.1, (hB 4 13).2 hL.2.2.2.2.2⟩,
    std_hS, (nB 5 7).2 h57, (nB 6 7).2 h67, (hB 0 8).2 hx8, std_tie⟩⟩

end Wit

theorem pick2 {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2) {a : α} (ha : a ∈ s) :
    ∃ b, b ≠ a ∧ s = {a, b} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hs
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, pair_comm _ _⟩

theorem pick3 {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) {a : α} (ha : a ∈ s) :
    ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ s = {a, b, c} := by
  have h2 : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨b, c, hbc, he⟩ := card_eq_two.1 h2
  have hb : b ∈ s.erase a := by rw [he]; simp
  have hc : c ∈ s.erase a := by rw [he]; simp
  refine ⟨b, c, (mem_erase.1 hb).1, (mem_erase.1 hc).1, hbc, ?_⟩
  rw [← insert_erase ha, he]

theorem pick3' {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : b ≠ a) : ∃ c, c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  obtain ⟨b', c', hb', hc', hbc', rfl⟩ := pick3 hs ha
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨c', hc', hbc'.symm, rfl⟩
  · exact ⟨b', hb', hbc', by ext; simp only [mem_insert, mem_singleton]; tauto⟩

namespace Wit

variable (W : Wit)

section frameLemmas

variable {W} {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
  (hi : i ∉ W.col x ∧ i ∉ W.col y)
include hxy hd hi

theorem c_one {c d e : Fin 14} (hc : c ∈ W.cOf x y) (hdC : d ∈ W.cOf x y) (heC : e ∈ W.cOf x y) (hde : d ≠ e)
    (hcd : d ∈ W.B c) : e ∉ W.B c := fun hce =>
  hde (card_le_one.1 ((W.c_graph hxy hd hi).1 c hc) d (mem_filter.2 ⟨hdC, hcd⟩) e (mem_filter.2 ⟨heC, hce⟩))

theorem l_cover {c d : Fin 14} (hc : c ∈ W.cOf x y) (hdC : d ∈ W.cOf x y) (hcd : d ∈ W.B c) {l : Fin 14}
    (hl : l ∈ W.lOf x y) : l ∈ W.B c ∨ l ∈ W.B d := by
  have g := (W.c_graph hxy hd hi).2.1
  obtain ⟨-, -, h3c, hdis⟩ := g c hc d hdC hcd
  obtain ⟨-, -, h3d, -⟩ := g d hdC c hc (W.bs hcd)
  by_contra hn
  push Not at hn
  have hsub : ((W.lOf x y).filter fun l => l ∈ W.B c) ∪ ((W.lOf x y).filter fun l => l ∈ W.B d) ⊆
      (W.lOf x y).erase l := by
    intro v hv
    simp only [mem_union, mem_filter] at hv
    rw [mem_erase]
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => hn.1 (e ▸ h2), h1⟩
    · exact ⟨fun e => hn.2 (e ▸ h2), h1⟩
  have hinter : ((W.lOf x y).filter fun l => l ∈ W.B c) ∩ ((W.lOf x y).filter fun l => l ∈ W.B d) = ∅ := by
    rw [← filter_and]; exact hdis
  have hu := card_union_add_card_inter ((W.lOf x y).filter fun l => l ∈ W.B c)
    ((W.lOf x y).filter fun l => l ∈ W.B d)
  rw [hinter, card_empty, add_zero, h3c, h3d] at hu
  have h5 := card_le_card hsub
  rw [card_erase_of_mem hl, W.lOf_card hxy hd] at h5
  omega

theorem page_of {l : Fin 14} (hl : l ∈ W.lOf x y) : ∃ p ∈ W.pagesOf x y, l ∈ W.B p := by
  have h : 0 < ((W.pagesOf x y).filter fun p => l ∈ W.B p).card := by
    rw [W.l_one_page hxy hd hi hl]; norm_num
  obtain ⟨p, hp⟩ := card_pos.1 h
  exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩

theorem page_uniq {l p q : Fin 14} (hl : l ∈ W.lOf x y) (hp : p ∈ W.pagesOf x y) (hq : q ∈ W.pagesOf x y)
    (h1 : l ∈ W.B p) (h2 : l ∈ W.B q) : p = q :=
  card_le_one.1 (W.l_one_page hxy hd hi hl).le p (mem_filter.2 ⟨hp, h1⟩) q (mem_filter.2 ⟨hq, h2⟩)

theorem omit_card {z : Fin 14} (hz : z ∈ W.cOf x y) (hiso : ∀ d ∈ W.cOf x y, d ∉ W.B z) :
    ((W.lOf x y).filter fun l => l ∉ W.B z).card = 2 := by
  have h4 := ((W.c_graph hxy hd hi).2.2.1 z hz hiso).2
  have h := card_filter_add_card_filter_not (s := W.lOf x y) (fun l => l ∈ W.B z)
  rw [h4, W.lOf_card hxy hd] at h
  omega

theorem sees_rest {z : Fin 14} (hz : z ∈ W.cOf x y) (hiso : ∀ d ∈ W.cOf x y, d ∉ W.B z) {a b l : Fin 14}
    (ha : a ∈ W.lOf x y) (hb : b ∈ W.lOf x y) (hab : a ≠ b) (haz : a ∉ W.B z) (hbz : b ∉ W.B z)
    (hl : l ∈ W.lOf x y) (hla : l ≠ a) (hlb : l ≠ b) : l ∈ W.B z := by
  by_contra hlz
  have hsub : ({a, b, l} : Finset (Fin 14)) ⊆ (W.lOf x y).filter fun l => l ∉ W.B z := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rw [mem_filter]
    rcases hc with rfl | rfl | rfl
    · exact ⟨ha, haz⟩
    · exact ⟨hb, hbz⟩
    · exact ⟨hl, hlz⟩
  have h3 := card_le_card hsub
  rw [W.omit_card hxy hd hi hz hiso, card_insert_of_notMem (by simp [hab, hla.symm]), card_pair hlb.symm] at h3
  omega

theorem omitter {z1 z2 z3 : Fin 14} (hC : W.cOf x y = {x, y, z1, z2, z3})
    (hzx : ∀ z ∈ ({z1, z2, z3} : Finset (Fin 14)), z ≠ x ∧ z ≠ y) (h12 : z1 ≠ z2) (h13 : z1 ≠ z3)
    (h23 : z2 ≠ z3) {l : Fin 14} (hl : l ∈ W.lOf x y) : ∃ z ∈ ({z1, z2, z3} : Finset (Fin 14)), l ∉ W.B z := by
  by_contra hno
  push Not at hno
  have t := (W.l_tight hxy hd hi).1 l hl
  have hle : ((W.cOf x y).filter fun c => l ∈ W.B c).card ≤ 3 := by omega
  have hxC : x ∈ W.cOf x y := W.mem_cOf.2 (Or.inl rfl)
  have hyC : y ∈ W.cOf x y := W.mem_cOf.2 (Or.inr (Or.inl rfl))
  have g1 := hzx z1 (by simp)
  have g2 := hzx z2 (by simp)
  have g3 := hzx z3 (by simp)
  have four : ∀ w, w ∈ W.cOf x y → l ∈ W.B w → w ≠ z1 → w ≠ z2 → w ≠ z3 → False := by
    intro w hw hlw n1 n2 n3
    have hsub : ({w, z1, z2, z3} : Finset (Fin 14)) ⊆ (W.cOf x y).filter fun c => l ∈ W.B c := by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      rw [mem_filter, hC]
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨hC ▸ hw, hlw⟩
      · exact ⟨by simp, hno _ (by simp)⟩
      · exact ⟨by simp, hno _ (by simp)⟩
      · exact ⟨by simp, hno _ (by simp)⟩
    have h4 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_insert_of_notMem (by simp [h12, h13]),
      card_pair h23] at h4
    omega
  rcases W.l_cover hxy hd hi hxC hyC hxy hl with hx | hy
  · exact four x hxC hx g1.1.symm g2.1.symm g3.1.symm
  · exact four y hyC hy g1.2.symm g2.2.symm g3.2.symm

end frameLemmas

theorem cOf_symm (x y : Fin 14) : W.cOf x y = W.cOf y x := by
  ext v; simp only [mem_cOf]; tauto

theorem pagesOf_symm (x y : Fin 14) : W.pagesOf x y = W.pagesOf y x := inter_comm _ _

theorem lOf_symm (x y : Fin 14) : W.lOf x y = W.lOf y x := by
  ext v; simp only [mem_lOf, W.pagesOf_symm x y, W.cOf_symm x y]

end Wit

namespace Wit

variable (W : Wit)

theorem lab_core {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {p1 p2 p3 c5 c6 c7 l8 l9 l10 l11 l12 l13 : Fin 14}
    (hP : W.pagesOf x y = {p1, p2, p3}) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hC : W.cOf x y = {x, y, c5, c6, c7})
    (hL1 : (W.lOf x y).filter (fun l => l ∈ W.B p1) = {l8, l9})
    (hL2 : (W.lOf x y).filter (fun l => l ∈ W.B p2) = {l10, l11})
    (hL3 : (W.lOf x y).filter (fun l => l ∈ W.B p3) = {l12, l13})
    (h57 : c7 ∉ W.B c5) (h67 : c7 ∉ W.B c6) (hx8 : l8 ∈ W.B x)
    (htie : (c6 ∈ W.B c5 ∧ l8 ∈ W.B c5 ∧ l8 ∉ W.B c7 ∧ (l9 ∉ W.B c7 ∨ l10 ∉ W.B c7)) ∨
      (c6 ∉ W.B c5 ∧ l8 ∉ W.B c5 ∧ (l9 ∈ W.B c5 → l9 ∉ W.B c6) ∧ (l9 ∉ W.B c5 → l10 ∉ W.B c6))) :
    ∃ f : Fin 14 → Fin 14, ∃ σ : Fin 7 → Fin 7, Function.Injective f ∧ Function.Injective σ ∧
      W.LabFacts f σ := by
  have hp1 : p1 ∈ W.pagesOf x y := by rw [hP]; simp
  have hp2 : p2 ∈ W.pagesOf x y := by rw [hP]; simp
  have hp3 : p3 ∈ W.pagesOf x y := by rw [hP]; simp
  have hcard : ∀ p, (W.col p).card = 3 := W.hcol
  have he : ∀ p ∈ W.pagesOf x y, ((W.col p).erase i).card = 2 := fun p hp => by
    rw [card_erase_of_mem (W.pages_i hxy hi hp), hcard]
  obtain ⟨s1, s2, -, hS1⟩ := card_eq_two.1 (he p1 hp1)
  obtain ⟨s3, s4, -, hS2⟩ := card_eq_two.1 (he p2 hp2)
  obtain ⟨s5, s6, -, hS3⟩ := card_eq_two.1 (he p3 hp3)
  have hc1 : W.col p1 = {i, s1, s2} := by rw [← insert_erase (W.pages_i hxy hi hp1), hS1]
  have hc2 : W.col p2 = {i, s3, s4} := by rw [← insert_erase (W.pages_i hxy hi hp2), hS2]
  have hc3 : W.col p3 = {i, s5, s6} := by rw [← insert_erase (W.pages_i hxy hi hp3), hS3]
  have m12 := (W.pages_meet hxy hd hi hp1 hp2 h12).1
  have m13 := (W.pages_meet hxy hd hi hp1 hp3 h13).1
  have m23 := (W.pages_meet hxy hd hi hp2 hp3 h23).1
  have u12 : (W.col p1 ∪ W.col p2).card = 5 := by
    have := card_union_add_card_inter (W.col p1) (W.col p2)
    rw [m12, card_singleton, hcard, hcard] at this; omega
  have i3 : (W.col p1 ∪ W.col p2) ∩ W.col p3 = {i} := by rw [union_inter_distrib_right, m13, m23, union_self]
  have u : (W.col p1 ∪ W.col p2 ∪ W.col p3).card = 7 := by
    have := card_union_add_card_inter (W.col p1 ∪ W.col p2) (W.col p3)
    rw [i3, card_singleton, u12, hcard] at this; omega
  have huniv : W.col p1 ∪ W.col p2 ∪ W.col p3 = univ := eq_univ_of_card _ (by rw [u]; simp)
  let σ : Fin 7 → Fin 7 := ![i, s1, s2, s3, s4, s5, s6]
  have hσs : Function.Surjective σ := by
    intro j
    have hj : j ∈ W.col p1 ∪ W.col p2 ∪ W.col p3 := huniv ▸ mem_univ j
    rw [hc1, hc2, hc3] at hj
    simp only [mem_union, mem_insert, mem_singleton] at hj
    rcases hj with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨0, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
  let f : Fin 14 → Fin 14 := ![x, y, p1, p2, p3, c5, c6, c7, l8, l9, l10, l11, l12, l13]
  have hfs : Function.Surjective f := by
    intro t
    rcases W.part (x := x) (y := y) t with ht | ht | ht
    · rw [hP] at ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
    · rw [hC] at ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
    · obtain ⟨p, hp, htp⟩ := W.page_of hxy hd hi ht
      have hm : t ∈ (W.lOf x y).filter (fun l => l ∈ W.B p) := mem_filter.2 ⟨ht, htp⟩
      rw [hP] at hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hL1] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        exacts [⟨8, rfl⟩, ⟨9, rfl⟩]
      · rw [hL2] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        exacts [⟨10, rfl⟩, ⟨11, rfl⟩]
      · rw [hL3] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        exacts [⟨12, rfl⟩, ⟨13, rfl⟩]
  have mL : ∀ {p a : Fin 14} {s : Finset (Fin 14)}, (W.lOf x y).filter (fun l => l ∈ W.B p) = s → a ∈ s →
      a ∈ W.B p := fun {p a s} h ha => (mem_filter.1 (h ▸ ha : a ∈ (W.lOf x y).filter fun l => l ∈ W.B p)).2
  refine ⟨f, σ, Finite.injective_iff_surjective.2 hfs, Finite.injective_iff_surjective.2 hσs, hxy, hd, hi.1,
    hi.2, hP, hC, ⟨mL (a := l8) hL1 (by simp), mL (a := l9) hL1 (by simp), mL (a := l10) hL2 (by simp),
    mL (a := l11) hL2 (by simp), mL (a := l12) hL3 (by simp), mL (a := l13) hL3 (by simp)⟩, ⟨hc1, hc2, hc3⟩, h57, h67, hx8, htie⟩

end Wit

namespace Wit

variable (W : Wit)

theorem lab_core2 {x0 y0 : Fin 14} (hxy0 : y0 ∈ W.B x0) (hd0 : W.col x0 ∩ W.col y0 = ∅) {i : Fin 7}
    (hi0 : i ∉ W.col x0 ∧ i ∉ W.col y0) {x y : Fin 14} (hsw : (x = x0 ∧ y = y0) ∨ (x = y0 ∧ y = x0))
    {p1 p2 p3 c5 c6 c7 l8 l9 l10 l11 l12 l13 : Fin 14}
    (hP : W.pagesOf x0 y0 = {p1, p2, p3}) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hC : ∀ t, t ∈ W.cOf x0 y0 ↔ t = x0 ∨ t = y0 ∨ t = c5 ∨ t = c6 ∨ t = c7)
    (hL1 : (W.lOf x0 y0).filter (fun l => l ∈ W.B p1) = {l8, l9})
    (hL2 : (W.lOf x0 y0).filter (fun l => l ∈ W.B p2) = {l10, l11})
    (hL3 : (W.lOf x0 y0).filter (fun l => l ∈ W.B p3) = {l12, l13})
    (h57 : c7 ∉ W.B c5) (h67 : c7 ∉ W.B c6) (hx8 : l8 ∈ W.B x)
    (htie : (c6 ∈ W.B c5 ∧ l8 ∈ W.B c5 ∧ l8 ∉ W.B c7 ∧ (l9 ∉ W.B c7 ∨ l10 ∉ W.B c7)) ∨
      (c6 ∉ W.B c5 ∧ l8 ∉ W.B c5 ∧ (l9 ∈ W.B c5 → l9 ∉ W.B c6) ∧ (l9 ∉ W.B c5 → l10 ∉ W.B c6))) :
    ∃ f : Fin 14 → Fin 14, ∃ σ : Fin 7 → Fin 7, Function.Injective f ∧ Function.Injective σ ∧
      W.LabFacts f σ := by
  have hxy : y ∈ W.B x := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy0
    · exact W.bs hxy0
  have hd : W.col x ∩ W.col y = ∅ := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd0
    · rw [inter_comm]; exact hd0
  have hi : i ∉ W.col x ∧ i ∉ W.col y := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hi0
    · exact ⟨hi0.2, hi0.1⟩
  have eP : W.pagesOf x y = W.pagesOf x0 y0 := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact W.pagesOf_symm _ _
  have eC : W.cOf x y = W.cOf x0 y0 := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact W.cOf_symm _ _
  have eL : W.lOf x y = W.lOf x0 y0 := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact W.lOf_symm _ _
  have hC' : W.cOf x y = {x, y, c5, c6, c7} := by
    ext t
    rw [eC, hC]
    simp only [mem_insert, mem_singleton]
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact or_left_comm
  exact W.lab_core hxy hd hi (eP.trans hP) h12 h13 h23 hC' (by rw [eL]; exact hL1) (by rw [eL]; exact hL2)
    (by rw [eL]; exact hL3) h57 h67 hx8 htie

theorem exists_lab : ∃ f : Fin 14 → Fin 14, ∃ σ : Fin 7 → Fin 7, Function.Injective f ∧ Function.Injective σ ∧
    W.LabFacts f σ := by
  obtain ⟨x0, y0, hxy0, hd0⟩ := W.exists_disjoint_edge
  obtain ⟨i, hi1, hi2⟩ := W.exists_omit hd0
  have hi : i ∉ W.col x0 ∧ i ∉ W.col y0 := ⟨hi1, hi2⟩
  have hne : x0 ≠ y0 := W.ne_of_adj hxy0
  have hx0C : x0 ∈ W.cOf x0 y0 := W.mem_cOf.2 (Or.inl rfl)
  have hy0C : y0 ∈ W.cOf x0 y0 := W.mem_cOf.2 (Or.inr (Or.inl rfl))
  have hCo : (((W.cOf x0 y0).erase x0).erase y0).card = 3 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hy0C⟩), card_erase_of_mem hx0C, W.cOf_card hxy0 hd0]
  obtain ⟨z1, z2, z3, h12, h13, h23, hz⟩ := card_eq_three.1 hCo
  have hzm : ∀ t ∈ ({z1, z2, z3} : Finset (Fin 14)), t ∈ W.cOf x0 y0 ∧ t ≠ x0 ∧ t ≠ y0 ∧
      t ∉ W.B x0 ∧ t ∉ W.B y0 := by
    intro t ht
    rw [← hz] at ht
    obtain ⟨hty, ht'⟩ := mem_erase.1 ht
    obtain ⟨htx, htC⟩ := mem_erase.1 ht'
    rcases W.mem_cOf.1 htC with e | e | e
    · exact absurd e htx
    · exact absurd e hty
    · exact ⟨htC, htx, hty, e⟩
  have hCset : ∀ t, t ∈ W.cOf x0 y0 ↔ t = x0 ∨ t = y0 ∨ t ∈ ({z1, z2, z3} : Finset (Fin 14)) := by
    intro t
    constructor
    · intro ht
      by_cases a : t = x0
      · exact Or.inl a
      by_cases b : t = y0
      · exact Or.inr (Or.inl b)
      exact Or.inr (Or.inr (by rw [← hz]; exact mem_erase.2 ⟨b, mem_erase.2 ⟨a, ht⟩⟩))
    · rintro (rfl | rfl | ht)
      · exact hx0C
      · exact hy0C
      · exact (hzm t ht).1
  obtain ⟨u, v, z, huvz, huv, huz, hvz, hzu, hzv, hcase⟩ : ∃ u v z : Fin 14,
      ({u, v, z} : Finset (Fin 14)) = {z1, z2, z3} ∧ u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ z ∉ W.B u ∧ z ∉ W.B v ∧
      (v ∈ W.B u ∨ v ∉ W.B u) := by
    have c1 := (hzm z1 (by simp)).1
    have c2 := (hzm z2 (by simp)).1
    have c3 := (hzm z3 (by simp)).1
    by_cases e12 : z2 ∈ W.B z1
    · exact ⟨z1, z2, z3, rfl, h12, h13, h23, W.c_one hxy0 hd0 hi c1 c2 c3 h23 e12, W.c_one hxy0 hd0 hi c2 c1 c3 h13 (W.bs e12), Or.inl e12⟩
    by_cases e13 : z3 ∈ W.B z1
    · exact ⟨z1, z3, z2, by ext; simp only [mem_insert, mem_singleton]; tauto, h13, h12, h23.symm, e12,
        W.c_one hxy0 hd0 hi c3 c1 c2 h12 (W.bs e13), Or.inl e13⟩
    by_cases e23 : z3 ∈ W.B z2
    · exact ⟨z2, z3, z1, by ext; simp only [mem_insert, mem_singleton]; tauto, h23, h12.symm, h13.symm,
        fun e => e12 (W.bs e), fun e => e13 (W.bs e), Or.inl e23⟩
    · exact ⟨z1, z2, z3, rfl, h12, h13, h23, e13, e23, Or.inr e12⟩
  have hS : ∀ t ∈ ({u, v, z} : Finset (Fin 14)), t ∈ W.cOf x0 y0 ∧ t ≠ x0 ∧ t ≠ y0 ∧ t ∉ W.B x0 ∧ t ∉ W.B y0 :=
    fun t ht => hzm t (huvz ▸ ht)
  have hCset' : W.cOf x0 y0 = {x0, y0, u, v, z} := by
    ext t
    rw [hCset, ← huvz]
    simp only [mem_insert, mem_singleton]
  have hS3 : ({u, v, z} : Finset (Fin 14)).card = 3 := card_eq_three.2 ⟨u, v, z, huv, huz, hvz, rfl⟩
  have hPc := W.pages_card hxy0 hd0
  have hLp : ∀ p ∈ W.pagesOf x0 y0, ((W.lOf x0 y0).filter fun l => l ∈ W.B p).card = 2 :=
    fun p hp => W.pages_L hxy0 hd0 hp
  have hLmem : ∀ {p a b : Fin 14}, (W.lOf x0 y0).filter (fun l => l ∈ W.B p) = {a, b} →
      a ∈ W.lOf x0 y0 ∧ a ∈ W.B p ∧ b ∈ W.lOf x0 y0 ∧ b ∈ W.B p := by
    intro p a b h
    have ha : a ∈ (W.lOf x0 y0).filter (fun l => l ∈ W.B p) := by rw [h]; simp
    have hb : b ∈ (W.lOf x0 y0).filter (fun l => l ∈ W.B p) := by rw [h]; simp
    exact ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2, (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩
  have orient : ∀ l ∈ W.lOf x0 y0, ∃ x y : Fin 14, ((x = x0 ∧ y = y0) ∨ (x = y0 ∧ y = x0)) ∧ l ∈ W.B x := by
    intro l hl
    rcases W.l_cover hxy0 hd0 hi hx0C hy0C hxy0 hl with h | h
    · exact ⟨x0, y0, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨y0, x0, Or.inr ⟨rfl, rfl⟩, h⟩
  have huC := (hS u (by simp)).1
  have hvC := (hS v (by simp)).1
  have hzC := (hS z (by simp)).1
  rcases hcase with huvE | huvN
  ·
    have hiso : ∀ d ∈ W.cOf x0 y0, d ∉ W.B z := by
      intro d hd
      rw [hCset'] at hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact fun e => (hS z (by simp)).2.2.2.1 (W.bs e)
      · exact fun e => (hS z (by simp)).2.2.2.2 (W.bs e)
      · exact fun e => hzu (W.bs e)
      · exact fun e => hzv (W.bs e)
      · exact W.hBirr _
    obtain ⟨o1, o2, ho12, hOeq⟩ := card_eq_two.1 (W.omit_card hxy0 hd0 hi hzC hiso)
    have ho1 : o1 ∈ W.lOf x0 y0 ∧ o1 ∉ W.B z :=
      mem_filter.1 (show o1 ∈ (W.lOf x0 y0).filter (fun l => l ∉ W.B z) by rw [hOeq]; simp)
    have ho2 : o2 ∈ W.lOf x0 y0 ∧ o2 ∉ W.B z :=
      mem_filter.1 (show o2 ∈ (W.lOf x0 y0).filter (fun l => l ∉ W.B z) by rw [hOeq]; simp)
    obtain ⟨p1, p2, p3, l8, l9, l10, l11, l12, l13, hP, hp12, hp13, hp23, hL1, hL2, hL3, h8z, h910⟩ :
        ∃ p1 p2 p3 l8 l9 l10 l11 l12 l13 : Fin 14, W.pagesOf x0 y0 = {p1, p2, p3} ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧
          p2 ≠ p3 ∧ (W.lOf x0 y0).filter (fun l => l ∈ W.B p1) = {l8, l9} ∧
          (W.lOf x0 y0).filter (fun l => l ∈ W.B p2) = {l10, l11} ∧
          (W.lOf x0 y0).filter (fun l => l ∈ W.B p3) = {l12, l13} ∧ l8 ∉ W.B z ∧
          (l9 ∉ W.B z ∨ l10 ∉ W.B z) := by
      obtain ⟨p1, hp1, ho1p⟩ := W.page_of hxy0 hd0 hi ho1.1
      obtain ⟨l9, -, hL1⟩ := pick2 (hLp p1 hp1) (mem_filter.2 ⟨ho1.1, ho1p⟩)
      by_cases hw : o2 = l9
      · obtain ⟨q, r, hq1, hr1, hqr, hPeq⟩ := pick3 hPc hp1
        have hq : q ∈ W.pagesOf x0 y0 := by rw [hPeq]; simp
        have hr : r ∈ W.pagesOf x0 y0 := by rw [hPeq]; simp
        obtain ⟨l10, l11, -, hL2⟩ := card_eq_two.1 (hLp q hq)
        obtain ⟨l12, l13, -, hL3⟩ := card_eq_two.1 (hLp r hr)
        exact ⟨p1, q, r, o1, l9, l10, l11, l12, l13, hPeq, hq1.symm, hr1.symm, hqr, hL1, hL2, hL3, ho1.2,
          Or.inl (hw ▸ ho2.2)⟩
      · obtain ⟨p2, hp2, ho2p⟩ := W.page_of hxy0 hd0 hi ho2.1
        have hp21 : p2 ≠ p1 := by
          intro e
          have hm : o2 ∈ (W.lOf x0 y0).filter (fun l => l ∈ W.B p1) := mem_filter.2 ⟨ho2.1, e ▸ ho2p⟩
          rw [hL1] at hm
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with e' | e'
          · exact ho12 e'.symm
          · exact hw e'
        obtain ⟨l11, -, hL2⟩ := pick2 (hLp p2 hp2) (mem_filter.2 ⟨ho2.1, ho2p⟩)
        obtain ⟨p3, h31, h32, hPeq⟩ := pick3' hPc hp1 hp2 hp21
        have hp3 : p3 ∈ W.pagesOf x0 y0 := by rw [hPeq]; simp
        obtain ⟨l12, l13, -, hL3⟩ := card_eq_two.1 (hLp p3 hp3)
        exact ⟨p1, p2, p3, o1, l9, o2, l11, l12, l13, hPeq, hp21.symm, h31.symm, h32.symm, hL1, hL2, hL3, ho1.2,
          Or.inr ho2.2⟩
    have l8L := (hLmem hL1).1
    obtain ⟨x, y, hsw, hx8⟩ := orient l8 l8L
    obtain ⟨c5, c6, hcsw, h65, h85⟩ : ∃ c5 c6 : Fin 14, ((c5 = u ∧ c6 = v) ∨ (c5 = v ∧ c6 = u)) ∧
        c6 ∈ W.B c5 ∧ l8 ∈ W.B c5 := by
      rcases W.l_cover hxy0 hd0 hi huC hvC huvE l8L with h | h
      · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, huvE, h⟩
      · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, W.bs huvE, h⟩
    have hC : ∀ t, t ∈ W.cOf x0 y0 ↔ t = x0 ∨ t = y0 ∨ t = c5 ∨ t = c6 ∨ t = z := by
      intro t
      rw [hCset']
      simp only [mem_insert, mem_singleton]
      rcases hcsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact or_congr_right (or_congr_right or_left_comm)
    have h57 : z ∉ W.B c5 := by rcases hcsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h67 : z ∉ W.B c6 := by rcases hcsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    exact W.lab_core2 hxy0 hd0 hi hsw hP hp12 hp13 hp23 hC hL1 hL2 hL3 h57 h67 hx8
      (Or.inl ⟨h65, h85, h8z, h910⟩)
  ·
    have nadj : ∀ a ∈ ({u, v, z} : Finset (Fin 14)), ∀ b ∈ ({u, v, z} : Finset (Fin 14)), b ∉ W.B a := by
      intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first
        | exact W.hBirr _
        | assumption
        | exact fun e => huvN (W.bs e)
        | exact fun e => hzu (W.bs e)
        | exact fun e => hzv (W.bs e)
    have hiso : ∀ a ∈ ({u, v, z} : Finset (Fin 14)), ∀ d ∈ W.cOf x0 y0, d ∉ W.B a := by
      intro a ha d hd
      rw [hCset'] at hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | h | h | h
      · exact fun e => (hS a ha).2.2.2.1 (W.bs e)
      · exact fun e => (hS a ha).2.2.2.2 (W.bs e)
      all_goals exact nadj a ha d (by simp [h])
    obtain ⟨p1, p2, p3, hp12, hp13, hp23, hP⟩ := card_eq_three.1 hPc
    have hp1 : p1 ∈ W.pagesOf x0 y0 := by rw [hP]; simp
    have hp2 : p2 ∈ W.pagesOf x0 y0 := by rw [hP]; simp
    have hp3 : p3 ∈ W.pagesOf x0 y0 := by rw [hP]; simp
    obtain ⟨l8, l9, h89, hL1⟩ := card_eq_two.1 (hLp p1 hp1)
    obtain ⟨l10, l11, -, hL2⟩ := card_eq_two.1 (hLp p2 hp2)
    obtain ⟨l12, l13, -, hL3⟩ := card_eq_two.1 (hLp p3 hp3)
    obtain ⟨l8L, l8p, l9L, l9p⟩ := hLmem hL1
    obtain ⟨l10L, l10p, -, -⟩ := hLmem hL2
    have h108 : l10 ≠ l8 := fun e => hp12 (W.page_uniq hxy0 hd0 hi l8L hp1 hp2 l8p (e ▸ l10p))
    have h109 : l10 ≠ l9 := fun e => hp12 (W.page_uniq hxy0 hd0 hi l9L hp1 hp2 l9p (e ▸ l10p))
    have hzx : ∀ t ∈ ({u, v, z} : Finset (Fin 14)), t ≠ x0 ∧ t ≠ y0 := fun t ht => ⟨(hS t ht).2.1, (hS t ht).2.2.1⟩
    have om : ∀ {l : Fin 14}, l ∈ W.lOf x0 y0 → ∃ t ∈ ({u, v, z} : Finset (Fin 14)), l ∉ W.B t :=
      fun hl => W.omitter hxy0 hd0 hi hCset' hzx huv huz hvz hl
    obtain ⟨x, y, hsw, hx8⟩ := orient l8 l8L
    obtain ⟨c5, hc5, h85⟩ := om l8L
    obtain ⟨a, b, ha5, hb5, hab, hSeq⟩ := pick3 hS3 hc5
    have hc5C : c5 ∈ W.cOf x0 y0 := (hS c5 hc5).1
    obtain ⟨hh, hhL, hh5, hh9, hh10⟩ : ∃ hh ∈ W.lOf x0 y0, hh ∈ W.B c5 ∧ (l9 ∈ W.B c5 → hh = l9) ∧
        (l9 ∉ W.B c5 → hh = l10) := by
      by_cases h95 : l9 ∈ W.B c5
      · exact ⟨l9, l9L, h95, fun _ => rfl, fun h => absurd h95 h⟩
      · exact ⟨l10, l10L, W.sees_rest hxy0 hd0 hi hc5C (hiso c5 hc5) l8L l9L h89 h85 h95 l10L h108 h109,
          fun h => absurd h h95, fun _ => rfl⟩
    obtain ⟨c6, hc6, hh6⟩ := om hhL
    have hc65 : c6 ≠ c5 := fun e => hh6 (e ▸ hh5)
    have hc6ab : c6 = a ∨ c6 = b := by
      rw [hSeq] at hc6
      simp only [mem_insert, mem_singleton] at hc6
      rcases hc6 with e | e | e
      · exact absurd e hc65
      · exact Or.inl e
      · exact Or.inr e
    obtain ⟨c7, h7ab⟩ : ∃ c7, (c6 = a ∧ c7 = b) ∨ (c6 = b ∧ c7 = a) := by
      rcases hc6ab with e | e
      · exact ⟨b, Or.inl ⟨e, rfl⟩⟩
      · exact ⟨a, Or.inr ⟨e, rfl⟩⟩
    have hc7 : c7 ∈ ({u, v, z} : Finset (Fin 14)) := by
      rw [hSeq]; rcases h7ab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    have hC : ∀ t, t ∈ W.cOf x0 y0 ↔ t = x0 ∨ t = y0 ∨ t = c5 ∨ t = c6 ∨ t = c7 := by
      intro t
      have e : t ∈ ({u, v, z} : Finset (Fin 14)) ↔ t = c5 ∨ t = c6 ∨ t = c7 := by
        rw [hSeq]
        simp only [mem_insert, mem_singleton]
        rcases h7ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Iff.rfl
        · exact or_congr_right or_comm
      rw [hCset', ← e]
      simp only [mem_insert, mem_singleton]
    exact W.lab_core2 hxy0 hd0 hi hsw hP hp12 hp13 hp23 hC hL1 hL2 hL3 (nadj c5 hc5 c7 hc7)
      (nadj c6 hc6 c7 hc7) hx8
      (Or.inr ⟨nadj c5 hc5 c6 hc6, h85, fun h => hh9 h ▸ hh6, fun h => hh10 h ▸ hh6⟩)

theorem normal_form (W₀ : Wit) : ∃ W' : Wit, W'.NFn := by
  obtain ⟨f, σ, hf, hσ, h⟩ := W₀.exists_lab
  obtain ⟨W', hW'⟩ := W₀.std_of_lab hf hσ h
  exact ⟨W', W'.std_nf hW'⟩

end Wit

theorem TGn_length : No7D.TGn.length = 1600 ∧ No7D.TGn2.length = 400 := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.No7
