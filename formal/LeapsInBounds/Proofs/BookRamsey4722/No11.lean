module

public import LeapsInBounds.Proofs.BookRamseyGen.Basic
import Mathlib.Tactic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open Finset LeapsInBounds.Proofs.BookRamseyGen

variable {V : Type*} [Fintype V] [DecidableEq V]

def dX (X : V → V → ℤ) (x : V) : ℤ := ∑ w, X x w

def cX (X : V → V → ℤ) (x y : V) : ℤ := ∑ w, X x w * X y w

structure Cell47 (X : V → V → ℤ) : Prop where
  symm : ∀ x y, X x y = X y x
  bin : ∀ x y, X x y = 0 ∨ X x y = 1
  diag : ∀ x, X x x = 0
  card : Fintype.card V = 22
  hi : ∀ x, dX X x ≤ 11
  red : ∀ x y, X x y = 1 → cX X x y ≤ 3
  blue : ∀ x y, x ≠ y → X x y = 0 → cX X x y ≤ dX X x + dX X y - 14

variable (X : V → V → ℤ)

def slack (u v x y w : V) : ℤ :=
  X x w * X y w - (X x w * (1 - X u w) * (1 - X v w) + X y w * (1 - X u w) * (1 - X v w) -
    (1 - X u w) * (1 - X v w) + ((if w = u then 1 else 0) + (if w = v then 1 else 0)))

omit [DecidableEq V] in
def eX (u v x : V) : ℤ := ∑ w, X x w * X u w * X v w

omit [DecidableEq V] in
theorem sum_out (u v z : V) :
    ∑ w, X z w * (1 - X u w) * (1 - X v w) = dX X z - cX X z u - cX X z v + eX X u v z := by
  have e : ∀ w, X z w * (1 - X u w) * (1 - X v w) =
      X z w - X z w * X u w - X z w * X v w + X z w * X u w * X v w := fun w => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, dX, cX, eX]

omit [DecidableEq V] in
theorem sum_Z (u v : V) :
    ∑ w, (1 - X u w) * (1 - X v w) = (Fintype.card V : ℤ) - dX X u - dX X v + cX X u v := by
  have e : ∀ w, (1 - X u w) * (1 - X v w) = 1 - X u w - X v w + X u w * X v w := fun w => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, dX, cX]

theorem two_page_id (u v x y : V) :
    cX X x y = (dX X x - cX X x u - cX X x v + eX X u v x) + (dX X y - cX X y u - cX X y v + eX X u v y) -
      ((Fintype.card V : ℤ) - dX X u - dX X v + cX X u v) + 2 + ∑ w, slack X u v x y w := by
  have h2 : ∑ w, ((if w = u then (1 : ℤ) else 0) + (if w = v then 1 else 0)) = 2 := by
    simp [sum_add_distrib]
  have hs : ∑ w, slack X u v x y w = cX X x y - (∑ w, X x w * (1 - X u w) * (1 - X v w) +
      ∑ w, X y w * (1 - X u w) * (1 - X v w) - ∑ w, (1 - X u w) * (1 - X v w) +
      ∑ w, ((if w = u then (1 : ℤ) else 0) + (if w = v then 1 else 0))) := by
    simp only [slack, sum_sub_distrib, sum_add_distrib, cX]
  rw [sum_out, sum_out, sum_Z, h2] at hs
  linarith

omit [Fintype V] in
theorem slack_nonneg (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y = 0 ∨ X x y = 1)
    (hdiag : ∀ x, X x x = 0) {u v x y : V} (huv : X u v = 1) (hux : X u x = 1) (hvx : X v x = 1)
    (huy : X u y = 1) (hvy : X v y = 1) (w : V) : 0 ≤ slack X u v x y w := by
  have ne : u ≠ v := by rintro rfl; rw [hdiag] at huv; omega
  have hvu : X v u = 1 := by rw [hsym]; exact huv
  have pt : X x w * (1 - X u w) * (1 - X v w) + X y w * (1 - X u w) * (1 - X v w) -
      (1 - X u w) * (1 - X v w) + ((if w = u then 1 else 0) + (if w = v then 1 else 0)) ≤ X x w * X y w := by
    by_cases e1 : w = u
    · subst e1
      have h1 : X x w = 1 := by rw [hsym]; exact hux
      have h2 : X y w = 1 := by rw [hsym]; exact huy
      simp only [hvu, hdiag, h1, h2, ne, ↓reduceIte]; norm_num
    by_cases e2 : w = v
    · subst e2
      have h1 : X x w = 1 := by rw [hsym]; exact hvx
      have h2 : X y w = 1 := by rw [hsym]; exact hvy
      simp only [huv, hdiag, h1, h2, e1, ↓reduceIte]; norm_num
    simp only [e1, e2, ↓reduceIte, add_zero]
    rcases h01 x w with a | a <;> rcases h01 y w with b | b <;> rcases h01 u w with c | c <;>
      rcases h01 v w with d | d <;> rw [a, b, c, d] <;> norm_num
  unfold slack
  linarith

omit [Fintype V] in
theorem slack_zero (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) {u v x y w : V} (hs : slack X u v x y w = 0)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    ((X u w = 1 ∨ X v w = 1) → X x w * X y w = 0) ∧ (X u w = 0 → X v w = 0 → X x w = 1 ∨ X y w = 1) := by
  unfold slack at hs
  simp only [hwu, hwv, ↓reduceIte, add_zero] at hs
  rcases h01 x w with a | a <;> rcases h01 y w with b | b <;> rcases h01 u w with c | c <;>
    rcases h01 v w with d | d <;> revert hs <;> norm_num [a, b, c, d]

omit [DecidableEq V] in
theorem cX_comm (a b : V) : cX X a b = cX X b a := by
  simp only [cX]; exact sum_congr rfl fun w _ => mul_comm _ _

def yv (v w : V) : ℤ := (if w = v then 0 else 1) * (1 - X v w)

def miss (v u w : V) : ℤ := yv X v w * (1 - X u w)

def cH (v u u' : V) : ℤ := ∑ w, X v w * X u w * X u' w

def sM (v u : V) : ℤ := ∑ w, miss X v u w

def xM (v u u' : V) : ℤ := ∑ w, miss X v u w * miss X v u' w

def iM (v w : V) : ℤ := ∑ u, X v u * miss X v u w

omit [Fintype V] in
theorem miss01 (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (v u w : V) :
    miss X v u w = 0 ∨ miss X v u w = 1 := by
  unfold miss yv
  by_cases e : w = v
  · simp [e]
  · rcases h01 v w with a | a <;> rcases h01 u w with b | b <;> simp [e, a, b]

theorem local_codeg (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (hsym : ∀ x y, X x y = X y x)
    (hdiag : ∀ x, X x x = 0) {v u u' : V} (hu : X v u = 1) (hu' : X v u' = 1) :
    cX X u u' = 1 + cH X v u u' + ∑ w, yv X v w - sM X v u - sM X v u' + xM X v u u' := by
  have pt : ∀ w, X u w * X u' w = (if w = v then (1 : ℤ) else 0) + X v w * X u w * X u' w + yv X v w -
      miss X v u w - miss X v u' w + miss X v u w * miss X v u' w := by
    intro w
    by_cases e : w = v
    · subst e
      have a : X u w = 1 := by rw [hsym]; exact hu
      have b : X u' w = 1 := by rw [hsym]; exact hu'
      simp [miss, yv, a, b, hdiag]
    · rcases h01 v w with c | c <;> rcases h01 u w with a | a <;> rcases h01 u' w with b | b <;>
        simp [miss, yv, e, a, b, c]
  have hs : ∑ w, (if w = v then (1 : ℤ) else 0) = 1 := by simp
  simp only [cX, cH, sM, xM]
  rw [sum_congr rfl (fun w _ => pt w)]
  simp only [sum_add_distrib, sum_sub_distrib, hs]

theorem sum_off_diag (a : V → ℤ) :
    ∑ u, ∑ u', (if u = u' then 0 else a u * a u') = (∑ u, a u) ^ 2 - ∑ u, a u ^ 2 := by
  have e : ∀ u u', (if u = u' then 0 else a u * a u') = a u * a u' - if u = u' then a u * a u' else 0 := by
    intro u u'; split_ifs <;> ring
  simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sq, sum_mul_sum]

theorem pairs_eq (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (v : V) :
    ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * xM X v u u') =
      ∑ w, (iM X v w ^ 2 - iM X v w) := by
  have inner : ∀ w, iM X v w ^ 2 - iM X v w =
      ∑ u, ∑ u', (if u = u' then 0 else (X v u * miss X v u w) * (X v u' * miss X v u' w)) := by
    intro w
    rw [sum_off_diag]
    have sq01 : ∀ u, (X v u * miss X v u w) ^ 2 = X v u * miss X v u w := by
      intro u
      rcases h01 v u with a | a <;> rcases miss01 X h01 v u w with b | b <;> simp [a, b]
    simp only [sq01, iM]
  have lhs : ∀ u u', (if u = u' then 0 else X v u * X v u' * xM X v u u') =
      ∑ w, (if u = u' then 0 else (X v u * miss X v u w) * (X v u' * miss X v u' w)) := by
    intro u u'
    split_ifs
    · simp
    · simp only [xM, mul_sum]
      apply sum_congr rfl; intro w _; ring
  simp only [lhs, inner]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro u _
  exact sum_comm

theorem convex (i : ℤ) : 8 * i - 20 ≤ i ^ 2 - i := by nlinarith [sq_nonneg (2 * i - 9)]

omit [DecidableEq V] in
theorem gram_nonneg {ι : Type*} [Fintype ι] (t : ι → ℤ) (m : ι → V → ℤ) :
    0 ≤ ∑ p, ∑ q, t p * t q * ∑ w, m p w * m q w := by
  have pt : ∀ w, (∑ p, t p * m p w) ^ 2 = ∑ p, ∑ q, t p * t q * (m p w * m q w) := by
    intro w
    rw [sq, sum_mul_sum]
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro q _
    ring
  have e : ∑ w, (∑ p, t p * m p w) ^ 2 = ∑ p, ∑ q, t p * t q * ∑ w, m p w * m q w := by
    simp only [pt, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro p _
    exact sum_comm
  rw [← e]
  exact sum_nonneg (fun w _ => sq_nonneg _)

def gramQ : Fin 6 → Fin 6 → ℤ :=
  ![![5, 1, 1, 2, 3, 3], ![1, 4, 2, 3, 2, 2], ![1, 2, 4, 3, 2, 2],
    ![2, 3, 3, 5, 1, 1], ![3, 2, 2, 1, 4, 2], ![3, 2, 2, 1, 2, 4]]

def tvec : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]

theorem gram_value : ∑ p, ∑ q, tvec p * tvec q * gramQ p q = -2 := by decide

section Sum146

variable {X}

omit [DecidableEq V] in
theorem sq01 (C : Cell47 X) (x y : V) : X x y * X x y = X x y := by
  rcases C.bin x y with h | h <;> rw [h] <;> norm_num

theorem yv_sum (C : Cell47 X) {v : V} (hv : dX X v = 11) : ∑ w, yv X v w = 10 := by
  have pt : ∀ w, yv X v w = 1 - X v w - (if w = v then 1 else 0) := by
    intro w; by_cases e : w = v
    · subst e; simp [yv, C.diag]
    · simp [yv, e]
  simp only [pt, sum_sub_distrib, sum_const, card_univ, C.card, sum_ite_eq', mem_univ, ↓reduceIte]
  have : ∑ w, X v w = 11 := hv
  rw [this]; norm_num

theorem sM_eq (C : Cell47 X) {v u : V} (hv : dX X v = 11) (hu : X v u = 1) :
    sM X v u = 11 - dX X u + cX X v u := by
  have pt : ∀ w, miss X v u w = 1 - X v w - X u w + X v w * X u w - (if w = v then 1 - X u w else 0) := by
    intro w; by_cases e : w = v
    · subst e; simp [miss, yv, C.diag]
    · simp [miss, yv, e]; ring
  have huv : X u v = 1 := by rw [C.symm]; exact hu
  simp only [sM, pt, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, C.card, sum_ite_eq', mem_univ,
    ↓reduceIte, huv]
  have a : ∑ w, X v w = 11 := hv
  have b : ∑ w, X u w = dX X u := rfl
  have c : ∑ w, X v w * X u w = cX X v u := rfl
  rw [a, b, c]; norm_num

omit [DecidableEq V] in
theorem cap_le (C : Cell47 X) {u u' : V} (hne : u ≠ u') :
    cX X u u' ≤ dX X u + dX X u' - 14 + X u u' * (17 - dX X u - dX X u') := by
  rcases C.bin u u' with h | h
  · have := C.blue u u' hne h; rw [h]; linarith
  · have := C.red u u' h; rw [h]; linarith

theorem pair_le (C : Cell47 X) {v u u' : V} (hv : dX X v = 11) (hu : X v u = 1) (hu' : X v u' = 1)
    (hne : u ≠ u') :
    xM X v u u' ≤ dX X u + dX X u' - 25 + X u u' * (17 - dX X u - dX X u') - cH X v u u' + sM X v u +
      sM X v u' := by
  have e := local_codeg X C.bin C.symm C.diag hu hu'
  rw [yv_sum C hv] at e
  have := cap_le C hne
  linarith

theorem off1 (C : Cell47 X) {v : V} (hv : dX X v = 11) (f : V → ℤ) :
    ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * f u) = 10 * ∑ u, X v u * f u := by
  have inner : ∀ u, ∑ u', (if u = u' then 0 else X v u * X v u' * f u) = 10 * (X v u * f u) := by
    intro u
    have e : ∀ u', (if u = u' then 0 else X v u * X v u' * f u) =
        X v u * X v u' * f u - if u = u' then X v u * X v u' * f u else 0 := by
      intro u'; split_ifs <;> ring
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    have a : ∑ u', X v u * X v u' * f u = X v u * f u * ∑ u', X v u' := by
      rw [mul_sum]; apply sum_congr rfl; intro u' _; ring
    have b : X v u * X v u * f u = X v u * f u := by rw [sq01 C]
    have c : ∑ u', X v u' = 11 := hv
    rw [a, b, c]; ring
  simp only [inner, ← mul_sum]

theorem off2 (C : Cell47 X) {v : V} (hv : dX X v = 11) (f : V → ℤ) :
    ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * f u') = 10 * ∑ u, X v u * f u := by
  have e : ∀ u u', (if u = u' then 0 else X v u * X v u' * f u') =
      (if u' = u then 0 else X v u' * X v u * f u') := by
    intro u u'
    by_cases h : u = u'
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]; ring
  rw [show (∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * f u')) =
      ∑ u, ∑ u', (if u' = u then 0 else X v u' * X v u * f u') from
    sum_congr rfl (fun u _ => sum_congr rfl (fun u' _ => e u u'))]
  rw [sum_comm]
  exact off1 C hv f

theorem offC (C : Cell47 X) (v : V) :
    ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * (X u u' * (17 - dX X u - dX X u'))) =
      ∑ u, X v u * ((17 - 2 * dX X u) * cX X v u) := by
  have drop : ∀ u u', (if u = u' then 0 else X v u * X v u' * (X u u' * (17 - dX X u - dX X u'))) =
      X v u * X v u' * (X u u' * (17 - dX X u - dX X u')) := by
    intro u u'; split_ifs with e
    · subst e; rw [C.diag]; ring
    · rfl
  simp only [drop]
  have split : ∀ u u', X v u * X v u' * (X u u' * (17 - dX X u - dX X u')) =
      X v u * (17 - dX X u) * (X v u' * X u u') - X v u' * dX X u' * (X v u * X u' u) := by
    intro u u'; rw [C.symm u u']; ring
  simp only [split, sum_sub_distrib]
  rw [sum_comm (f := fun u u' => X v u' * dX X u' * (X v u * X u' u))]
  have h1 : ∀ u, ∑ u', X v u * (17 - dX X u) * (X v u' * X u u') = X v u * (17 - dX X u) * cX X v u := by
    intro u; rw [← mul_sum]; congr 1
  have h2 : ∀ u', ∑ u, X v u' * dX X u' * (X v u * X u' u) = X v u' * dX X u' * cX X v u' := by
    intro u'; rw [← mul_sum]; congr 1
  simp only [h1, h2, ← sum_sub_distrib]
  apply sum_congr rfl; intro u _; ring

theorem offD (C : Cell47 X) (v : V) :
    ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * cH X v u u') =
      ∑ w, X v w * (cX X v w ^ 2 - cX X v w) := by
  have pt : ∀ w, X v w * (cX X v w ^ 2 - cX X v w) =
      ∑ u, ∑ u', (if u = u' then 0 else X v w * ((X v u * X u w) * (X v u' * X u' w))) := by
    intro w
    have e : ∀ u u', (if u = u' then 0 else X v w * ((X v u * X u w) * (X v u' * X u' w))) =
        X v w * (if u = u' then 0 else (X v u * X u w) * (X v u' * X u' w)) := by
      intro u u'; split_ifs <;> ring
    simp only [e, ← mul_sum]
    rw [sum_off_diag]
    have a : ∑ u, X v u * X u w = cX X v w := by
      simp only [cX]; apply sum_congr rfl; intro u _; rw [C.symm u w]
    have b : ∀ u, (X v u * X u w) ^ 2 = X v u * X u w := by
      intro u; rcases C.bin v u with p | p <;> rcases C.bin u w with q | q <;> rw [p, q] <;> norm_num
    simp only [b, a]
  have lhs : ∀ u u', (if u = u' then 0 else X v u * X v u' * cH X v u u') =
      ∑ w, (if u = u' then 0 else X v w * ((X v u * X u w) * (X v u' * X u' w))) := by
    intro u u'
    split_ifs
    · simp
    · simp only [cH, mul_sum]; apply sum_congr rfl; intro w _; ring
  simp only [lhs, pt]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro u _
  exact sum_comm

theorem iM_sum (_C : Cell47 X) (v : V) : ∑ w, iM X v w = ∑ u, X v u * sM X v u := by
  simp only [iM, sM, mul_sum]; exact sum_comm

theorem moment_lb (C : Cell47 X) {v : V} (hv : dX X v = 11) :
    8 * ∑ w, iM X v w - 200 ≤ ∑ w, (iM X v w ^ 2 - iM X v w) := by
  have pt : ∀ w, yv X v w * (8 * iM X v w - 20) ≤ iM X v w ^ 2 - iM X v w := by
    intro w
    have hy : yv X v w = 0 ∨ yv X v w = 1 := by
      unfold yv; by_cases e : w = v
      · simp [e]
      · rcases C.bin v w with a | a <;> simp [e, a]
    rcases hy with h | h
    · have : iM X v w = 0 := by
        simp only [iM]; apply sum_eq_zero; intro u _; simp [miss, h]
      rw [h, this]; norm_num
    · rw [h, one_mul]; exact convex _
  have yi : ∀ w, yv X v w * iM X v w = iM X v w := by
    intro w
    have hy : yv X v w = 0 ∨ yv X v w = 1 := by
      unfold yv; by_cases e : w = v
      · simp [e]
      · rcases C.bin v w with a | a <;> simp [e, a]
    rcases hy with h | h
    · rw [h]; simp only [iM, zero_mul]; symm; apply sum_eq_zero; intro u _; simp [miss, h]
    · rw [h, one_mul]
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  have e : ∑ w, yv X v w * (8 * iM X v w - 20) = 8 * ∑ w, iM X v w - 20 * ∑ w, yv X v w := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · apply sum_congr rfl; intro w _
      rw [show yv X v w * (8 * iM X v w) = 8 * (yv X v w * iM X v w) by ring, yi w]
    · apply sum_congr rfl; intro w _; ring
  rw [e, yv_sum C hv] at s
  linarith

theorem sum146 (C : Cell47 X) {v : V} (hv : dX X v = 11) :
    1098 ≤ ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) := by

  have up : ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * xM X v u u') ≤
      ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' *
        ((dX X u + sM X v u - 12) + (dX X u' + sM X v u' - 13) + X u u' * (17 - dX X u - dX X u') -
          cH X v u u')) := by
    apply sum_le_sum; intro u _; apply sum_le_sum; intro u' _
    split_ifs with e
    · exact le_rfl
    · rcases C.bin v u with a | a <;> rcases C.bin v u' with b | b
      · rw [a, b]; norm_num
      · rw [a]; norm_num
      · rw [b]; norm_num
      · simp only [a, b, one_mul]
        have := pair_le C hv a b e
        linarith
  have ev : ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' *
        ((dX X u + sM X v u - 12) + (dX X u' + sM X v u' - 13) + X u u' * (17 - dX X u - dX X u') -
          cH X v u u')) =
      10 * ∑ u, X v u * (dX X u + sM X v u - 12) + 10 * ∑ u, X v u * (dX X u + sM X v u - 13) +
        ∑ u, X v u * ((17 - 2 * dX X u) * cX X v u) - ∑ w, X v w * (cX X v w ^ 2 - cX X v w) := by
    rw [← off1 C hv, ← off2 C hv, ← offC C v, ← offD C v]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro u' _
    split_ifs <;> ring
  have lb := moment_lb C hv
  rw [iM_sum C v] at lb
  rw [pairs_eq X C.bin v, ev] at up

  have sub : ∀ u, X v u * sM X v u = X v u * (11 - dX X u + cX X v u) := by
    intro u; rcases C.bin v u with a | a
    · rw [a]; ring
    · rw [a, sM_eq C hv a]
  have deg : ∑ u, X v u = 11 := hv
  have e1 : ∑ u, X v u * (dX X u + sM X v u - 12) = ∑ u, X v u * (cX X v u - 1) := by
    apply sum_congr rfl; intro u _
    have := sub u; linear_combination this
  have e2 : ∑ u, X v u * (dX X u + sM X v u - 13) = ∑ u, X v u * (cX X v u - 2) := by
    apply sum_congr rfl; intro u _
    have := sub u; linear_combination this
  have e3 : ∑ u, X v u * sM X v u = ∑ u, X v u * (11 - dX X u + cX X v u) := sum_congr rfl (fun u _ => sub u)
  rw [e1, e2] at up
  rw [e3] at lb
  have fin : ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) =
      (10 * ∑ u, X v u * (cX X v u - 1) + 10 * ∑ u, X v u * (cX X v u - 2) +
        ∑ u, X v u * ((17 - 2 * dX X u) * cX X v u) - ∑ w, X v w * (cX X v w ^ 2 - cX X v w)) -
      8 * ∑ u, X v u * (11 - dX X u + cX X v u) + 118 * ∑ u, X v u := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _; ring
  rw [fin, deg]
  linarith

end Sum146

section Saturation

variable {X}

def Rt (Y : V → V → ℤ) (v u u' : V) : ℤ :=
  (dX Y u + sM Y v u - 12) + (dX Y u' + sM Y v u' - 13) + Y u u' * (17 - dX Y u - dX Y u') - cH Y v u u'

theorem sum146_slack (C : Cell47 X) {v : V} (hv : dX X v = 11) :
    ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * (Rt X v u u' - xM X v u u')) ≤
      ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) - 1098 := by
  have split : ∀ u u', (if u = u' then 0 else X v u * X v u' * (Rt X v u u' - xM X v u u')) =
      (if u = u' then 0 else X v u * X v u' * Rt X v u u') - (if u = u' then 0 else X v u * X v u' * xM X v u u') := by
    intro u u'; split_ifs <;> ring
  simp only [split, sum_sub_distrib]
  have ev : ∑ u, ∑ u', (if u = u' then 0 else X v u * X v u' * Rt X v u u') =
      10 * ∑ u, X v u * (dX X u + sM X v u - 12) + 10 * ∑ u, X v u * (dX X u + sM X v u - 13) +
        ∑ u, X v u * ((17 - 2 * dX X u) * cX X v u) - ∑ w, X v w * (cX X v w ^ 2 - cX X v w) := by
    rw [← off1 C hv, ← off2 C hv, ← offC C v, ← offD C v]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro u' _
    unfold Rt
    split_ifs <;> ring
  have lb := moment_lb C hv
  rw [iM_sum C v] at lb
  rw [pairs_eq X C.bin v, ev]
  have sub : ∀ u, X v u * sM X v u = X v u * (11 - dX X u + cX X v u) := by
    intro u; rcases C.bin v u with a | a
    · rw [a]; ring
    · rw [a, sM_eq C hv a]
  have deg : ∑ u, X v u = 11 := hv
  have e1 : ∑ u, X v u * (dX X u + sM X v u - 12) = ∑ u, X v u * (cX X v u - 1) := by
    apply sum_congr rfl; intro u _
    have := sub u; linear_combination this
  have e2 : ∑ u, X v u * (dX X u + sM X v u - 13) = ∑ u, X v u * (cX X v u - 2) := by
    apply sum_congr rfl; intro u _
    have := sub u; linear_combination this
  have e3 : ∑ u, X v u * sM X v u = ∑ u, X v u * (11 - dX X u + cX X v u) := sum_congr rfl (fun u _ => sub u)
  rw [e1, e2]
  rw [e3] at lb
  have fin : ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) =
      (10 * ∑ u, X v u * (cX X v u - 1) + 10 * ∑ u, X v u * (cX X v u - 2) +
        ∑ u, X v u * ((17 - 2 * dX X u) * cX X v u) - ∑ w, X v w * (cX X v w ^ 2 - cX X v w)) -
      8 * ∑ u, X v u * (11 - dX X u + cX X v u) + 118 * ∑ u, X v u := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _; ring
  rw [fin, deg]
  linarith

theorem slack_term_nonneg (C : Cell47 X) {v : V} (hv : dX X v = 11) (u u' : V) :
    0 ≤ (if u = u' then 0 else X v u * X v u' * (Rt X v u u' - xM X v u u')) := by
  split_ifs with e
  · exact le_rfl
  · rcases C.bin v u with a | a <;> rcases C.bin v u' with b | b
    · rw [a, b]; norm_num
    · rw [a]; norm_num
    · rw [b]; norm_num
    · rw [a, b, one_mul, one_mul]
      have := pair_le C hv a b e
      unfold Rt; linarith

theorem saturate (C : Cell47 X) {v : V} (hv : dX X v = 11)
    (hsum : ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) = 1098)
    {u u' : V} (hu : X v u = 1) (hu' : X v u' = 1) (hne : u ≠ u') :
    cX X u u' = dX X u + dX X u' - 14 + X u u' * (17 - dX X u - dX X u') := by
  have tot := sum146_slack C hv
  rw [hsum, sub_self] at tot
  have inner : ∀ a, 0 ≤ ∑ b, (if a = b then 0 else X v a * X v b * (Rt X v a b - xM X v a b)) :=
    fun a => sum_nonneg fun b _ => slack_term_nonneg C hv a b
  have h1 := single_le_sum (fun a _ => inner a) (mem_univ u)
  have h2 := single_le_sum (fun b _ => slack_term_nonneg C hv u b) (mem_univ u')
  have zero : (if u = u' then 0 else X v u * X v u' * (Rt X v u u' - xM X v u u')) = 0 := by
    have := slack_term_nonneg C hv u u'
    linarith
  rw [ite_eq_right hne, hu, hu', one_mul, one_mul] at zero
  have e := local_codeg X C.bin C.symm C.diag hu hu'
  rw [yv_sum C hv] at e
  unfold Rt at zero
  linarith

end Saturation

section Step2

variable {X}

theorem vertex_bound (d h : ℤ) (h9 : 9 ≤ d) (h11 : d ≤ 11) (h0 : 0 ≤ h) (h3 : h ≤ 3)
    (hd11 : d = 11 → h = 0) (hd10 : d = 10 → h = 0 ∨ h = 3) :
    8 * d + (30 - 2 * d) * h - h ^ 2 + ((if d = 9 then 2 else 0) + (if h = 0 then 13 else 0) +
      (if h = 1 then 16 else 0) + (if h = 2 then 7 else 0)) ≤ 101 := by
  revert hd11 hd10
  interval_cases d <;> interval_cases h <;> norm_num

omit [DecidableEq V] in
theorem h_nonneg (C : Cell47 X) (v u : V) : 0 ≤ cX X v u :=
  sum_nonneg fun w _ => by rcases C.bin v w with a | a <;> rcases C.bin u w with b | b <;> rw [a, b] <;> norm_num

noncomputable def ltV (u w : V) : Prop := Fintype.equivFin V u < Fintype.equivFin V w

noncomputable instance (u w : V) : Decidable (ltV u w) := by unfold ltV; infer_instance

omit [DecidableEq V] in
theorem even_sym (a : V → V → ℤ) (hs : ∀ u w, a u w = a w u) (hd : ∀ u, a u u = 0) :
    Even (∑ u, ∑ w, a u w) := by
  classical
  have split : ∀ u w, a u w = (if ltV u w then a u w else 0) + (if ltV w u then a u w else 0) := by
    intro u w
    by_cases e : u = w
    · subst e; simp [ltV, hd]
    · have ne : Fintype.equivFin V u ≠ Fintype.equivFin V w := fun h => e ((Fintype.equivFin V).injective h)
      rcases lt_or_gt_of_ne ne with l | l
      · have : ¬ ltV w u := by unfold ltV; omega
        rw [ite_eq_left (show ltV u w from l), ite_eq_right this]; ring
      · have : ¬ ltV u w := by unfold ltV; omega
        rw [ite_eq_right this, ite_eq_left (show ltV w u from l)]; ring
  have second : ∑ u, ∑ w, (if ltV w u then a u w else 0) = ∑ u, ∑ w, (if ltV u w then a u w else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    rw [hs]
  rw [show ∑ u, ∑ w, a u w = ∑ u, ∑ w, ((if ltV u w then a u w else 0) + (if ltV w u then a u w else 0)) from
    sum_congr rfl (fun u _ => sum_congr rfl (fun w _ => split u w))]
  simp only [sum_add_distrib, second]
  exact ⟨_, rfl⟩

omit [DecidableEq V] in
theorem h_sum_even (C : Cell47 X) (v : V) : Even (∑ u, X v u * cX X v u) := by
  have e : ∑ u, X v u * cX X v u = ∑ u, ∑ w, X v u * X v w * X u w := by
    apply sum_congr rfl; intro u _; simp only [cX, mul_sum]; apply sum_congr rfl; intro w _; ring
  rw [e]
  apply even_sym
  · intro u w; rw [C.symm u w]; ring
  · intro u; rw [C.diag]; ring

theorem two_points (g : V → ℤ) (h01 : ∀ w, g w = 0 ∨ g w = 1) (h2 : ∑ w, g w = 2) :
    ∃ y z, y ≠ z ∧ g y = 1 ∧ g z = 1 := by
  have e : ∑ w, g w = ((univ.filter (fun w => g w = 1)).card : ℤ) := by
    rw [natCast_card_filter]
    apply sum_congr rfl; intro w _; rcases h01 w with h | h <;> simp [h]
  rw [e] at h2
  have : (univ.filter (fun w => g w = 1)).card = 2 := by exact_mod_cast h2
  obtain ⟨y, z, hyz, hs⟩ := card_eq_two.mp this
  have hy : y ∈ univ.filter (fun w => g w = 1) := by rw [hs]; simp
  have hz : z ∈ univ.filter (fun w => g w = 1) := by rw [hs]; simp
  exact ⟨y, z, hyz, (mem_filter.mp hy).2, (mem_filter.mp hz).2⟩

set_option maxHeartbeats 400000 in
theorem step2_arith (C : Cell47 X) {v : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    (hk : ∃ u, X v u = 1 ∧ dX X u = 9)
    (hl11 : ∀ u, X v u = 1 → dX X u = 11 → cX X v u = 0)
    (hl10 : ∀ u, X v u = 1 → dX X u = 10 → cX X v u = 0 ∨ cX X v u = 3)
    (hlow : ∀ x w, X v x = 1 → cX X v x = 2 → X v w = 1 → X x w = 1 → dX X w = 9) :
    ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) = 1098 ∧
      ∑ u, X v u * (if dX X u = 9 then 1 else 0) = 3 ∧
      ∑ u, X v u * (if cX X v u = 2 then 1 else 0) = 1 ∧
      ∀ u, X v u = 1 → cX X v u = 2 ∨ cX X v u = 3 := by
  set f : V → ℤ := fun u => 8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2 with hf
  set pen : V → ℤ := fun u => (if dX X u = 9 then 2 else 0) + (if cX X v u = 0 then 13 else 0) +
    (if cX X v u = 1 then 16 else 0) + (if cX X v u = 2 then 7 else 0) with hpen
  have deg : ∑ u, X v u = 11 := hv
  have lb := sum146 C hv
  have vb : ∀ u, X v u * (f u + pen u) ≤ X v u * 101 := by
    intro u
    rcases C.bin v u with a | a
    · rw [a]; norm_num
    · rw [a, one_mul, one_mul]
      exact vertex_bound _ _ (h9 u a) (C.hi u) (h_nonneg C v u) (C.red v u a) (hl11 u a) (hl10 u a)
  have total : ∑ u, X v u * f u + ∑ u, X v u * pen u ≤ 1111 := by
    have := sum_le_sum (fun u (_ : u ∈ univ) => vb u)
    simp only [mul_add, sum_add_distrib, ← sum_mul, deg] at this
    linarith

  set k := ∑ u, X v u * (if dX X u = 9 then 1 else 0)
  set i0 := ∑ u, X v u * (if cX X v u = 0 then 1 else 0)
  set i1 := ∑ u, X v u * (if cX X v u = 1 then 1 else 0)
  set i2 := ∑ u, X v u * (if cX X v u = 2 then 1 else 0)
  have pe : ∑ u, X v u * pen u = 2 * k + 13 * i0 + 16 * i1 + 7 * i2 := by
    simp only [hpen, k, i0, i1, i2, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro u _; split_ifs <;> ring
  have nn : ∀ (p : V → Prop) [DecidablePred p], 0 ≤ ∑ u, X v u * (if p u then (1 : ℤ) else 0) := by
    intro p _; exact sum_nonneg fun u _ => by rcases C.bin v u with a | a <;> rw [a] <;> split_ifs <;> norm_num
  have k1 : 1 ≤ k := by
    obtain ⟨u0, hu0, hd0⟩ := hk
    have := single_le_sum (f := fun u => X v u * (if dX X u = 9 then (1 : ℤ) else 0))
      (fun u _ => by rcases C.bin v u with a | a <;> rw [a] <;> split_ifs <;> norm_num) (mem_univ u0)
    simp only [hu0, hd0, ↓reduceIte, mul_one] at this
    exact this
  have h0' := nn (fun u => cX X v u = 0)
  have h1' := nn (fun u => cX X v u = 1)
  have h2' := nn (fun u => cX X v u = 2)
  have i0z : i0 = 0 := by linarith
  have i1z : i1 = 0 := by linarith
  have i2le : i2 ≤ 1 := by linarith

  have zero_of : ∀ (p : V → Prop) [DecidablePred p], ∑ u, X v u * (if p u then (1 : ℤ) else 0) = 0 →
      ∀ u, X v u = 1 → ¬ p u := by
    intro p _ hz u hu hp
    have := single_le_sum (f := fun u => X v u * (if p u then (1 : ℤ) else 0))
      (fun u _ => by rcases C.bin v u with a | a <;> rw [a] <;> split_ifs <;> norm_num) (mem_univ u)
    simp only [hu, hp, ↓reduceIte, mul_one] at this
    linarith
  have h23 : ∀ u, X v u = 1 → cX X v u = 2 ∨ cX X v u = 3 := by
    intro u hu
    have a : ¬ cX X v u = 0 := zero_of (fun u => cX X v u = 0) i0z u hu
    have b : ¬ cX X v u = 1 := zero_of (fun u => cX X v u = 1) i1z u hu
    have c0 := h_nonneg C v u
    have c3 := C.red v u hu
    omega

  have hs : ∑ u, X v u * cX X v u = 33 - i2 := by
    have pt : ∀ u, X v u * cX X v u = 3 * X v u - X v u * (if cX X v u = 2 then 1 else 0) := by
      intro u; rcases C.bin v u with a | a
      · rw [a]; simp
      · rw [a]; rcases h23 u a with h | h <;> simp [h]
    simp only [pt, sum_sub_distrib, ← mul_sum, deg, i2]
    ring
  have par := h_sum_even C v
  rw [hs] at par
  have i2one : i2 = 1 := by
    obtain ⟨r, hr⟩ := par
    omega

  have k3 : 3 ≤ k := by
    obtain ⟨x, hx, hx2⟩ : ∃ x, X v x = 1 ∧ cX X v x = 2 := by
      have ne : ∑ u, X v u * (if cX X v u = 2 then (1 : ℤ) else 0) ≠ 0 := by
        change i2 ≠ 0; rw [i2one]; norm_num
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
      have a : X v u = 1 := by
        rcases C.bin v u with a | a
        · rw [a, zero_mul] at hu; exact absurd rfl hu
        · exact a
      have b : cX X v u = 2 := by
        by_contra hb; rw [ite_eq_right hb, mul_zero] at hu; exact hu rfl
      exact ⟨u, a, b⟩
    obtain ⟨y, z, hyz, hy, hz⟩ := two_points (fun w => X v w * X x w)
      (fun w => by rcases C.bin v w with a | a <;> rcases C.bin x w with b | b <;> rw [a, b] <;> norm_num) hx2
    have hy' : X v y * X x y = 1 := hy
    have hz' : X v z * X x z = 1 := hz
    have hvy : X v y = 1 := by
      rcases C.bin v y with a | a
      · rw [a, zero_mul] at hy'; norm_num at hy'
      · exact a
    have hxy : X x y = 1 := by
      rcases C.bin x y with b | b
      · rw [b, mul_zero] at hy'; norm_num at hy'
      · exact b
    have hvz : X v z = 1 := by
      rcases C.bin v z with a | a
      · rw [a, zero_mul] at hz'; norm_num at hz'
      · exact a
    have hxz : X x z = 1 := by
      rcases C.bin x z with b | b
      · rw [b, mul_zero] at hz'; norm_num at hz'
      · exact b
    have dy := hlow x y hx hx2 hvy hxy
    have dz := hlow x z hx hx2 hvz hxz
    have dx : dX X x = 9 := by
      have := h9 x hx; have := C.hi x
      rcases (show dX X x = 9 ∨ dX X x = 10 ∨ dX X x = 11 by omega) with e | e | e
      · exact e
      · rcases hl10 x hx e with h | h <;> omega
      · have := hl11 x hx e; omega
    have nxy : x ≠ y := by rintro rfl; rw [C.diag] at hxy; norm_num at hxy
    have nxz : x ≠ z := by rintro rfl; rw [C.diag] at hxz; norm_num at hxz
    have sub : ({x, y, z} : Finset V) ⊆ univ := subset_univ _
    have le := sum_le_sum_of_subset_of_nonneg sub
      (f := fun u => X v u * (if dX X u = 9 then (1 : ℤ) else 0))
      (fun u _ _ => by rcases C.bin v u with a | a <;> rw [a] <;> split_ifs <;> norm_num)
    rw [sum_insert (by simp [nxy, nxz]), sum_insert (by simp [hyz]), sum_singleton] at le
    simp only [hx, hvy, hvz, dx, dy, dz, ↓reduceIte, mul_one] at le
    have hk' : k = ∑ u, X v u * (if dX X u = 9 then (1 : ℤ) else 0) := rfl
    linarith [le, hk']
  have keq : k = 3 := by linarith
  refine ⟨?_, keq, i2one, h23⟩
  linarith

end Step2

section Local

variable {X}

omit [DecidableEq V] in
theorem exists_one (g : V → ℤ) (h01 : ∀ w, g w = 0 ∨ g w = 1) (h1 : 1 ≤ ∑ w, g w) : ∃ y, g y = 1 := by
  by_contra hno
  push Not at hno
  have : ∑ w, g w = 0 := sum_eq_zero fun w _ => (h01 w).resolve_right (hno w)
  omega

theorem exists_other (g : V → ℤ) (h01 : ∀ w, g w = 0 ∨ g w = 1) (h2 : 2 ≤ ∑ w, g w) (x : V) :
    ∃ y, y ≠ x ∧ g y = 1 := by
  by_contra hno
  push Not at hno
  have : ∑ w, g w ≤ ∑ w, (if w = x then 1 else 0 : ℤ) := by
    apply sum_le_sum; intro w _
    by_cases e : w = x
    · subst e; rcases h01 w with h | h <;> simp [h]
    · rcases h01 w with h | h
      · simp [e, h]
      · exact absurd h (hno w e)
  simp at this
  omega

omit [DecidableEq V] in
theorem tri_ie (C : Cell47 X) (a b c : V) :
    dX X a + dX X b + dX X c - cX X a b - cX X a c - cX X b c ≤ 22 := by
  have pt : ∀ w, X a w + X b w + X c w - X a w * X b w - X a w * X c w - X b w * X c w ≤ 1 := by
    intro w
    rcases C.bin a w with p | p <;> rcases C.bin b w with q | q <;> rcases C.bin c w with r | r <;>
      rw [p, q, r] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, C.card] at s
  simp only [dX, cX]
  norm_num at s
  linarith

omit [DecidableEq V] in
theorem trip_nonneg (C : Cell47 X) (a b c w : V) : 0 ≤ X a w * X b w * X c w := by
  rcases C.bin a w with p | p <;> rcases C.bin b w with q | q <;> rcases C.bin c w with r | r <;>
    rw [p, q, r] <;> norm_num

omit [DecidableEq V] in
theorem both_of (C : Cell47 X) {a b w : V} (h : X a w * X b w = 1) : X a w = 1 ∧ X b w = 1 := by
  rcases C.bin a w with p | p
  · rw [p, zero_mul] at h; norm_num at h
  · rcases C.bin b w with q | q
    · rw [q, mul_zero] at h; norm_num at h
    · exact ⟨p, q⟩

theorem page_pair (C : Cell47 X) {u v x y : V} (huv : X u v = 1) (hux : X u x = 1) (hvx : X v x = 1)
    (huy : X u y = 1) (hvy : X v y = 1) :
    dX X x + dX X y - (cX X x u + cX X x v + cX X y u + cX X y v) + 2 + 2 * X x y -
      (22 - dX X u - dX X v + cX X u v) ≤ cX X x y := by
  have id := two_page_id X u v x y
  have sl : 0 ≤ ∑ w, slack X u v x y w :=
    sum_nonneg fun w _ => slack_nonneg X C.symm C.bin C.diag huv hux hvx huy hvy w
  have ex : X x y ≤ eX X u v x := by
    have := single_le_sum (f := fun w => X x w * X u w * X v w) (fun w _ => trip_nonneg C x u v w) (mem_univ y)
    unfold eX; simpa [huy, hvy] using this
  have ey : X y x ≤ eX X u v y := by
    have := single_le_sum (f := fun w => X y w * X u w * X v w) (fun w _ => trip_nonneg C y u v w) (mem_univ x)
    unfold eX; simpa [hux, hvx] using this
  rw [C.card] at id
  rw [C.symm y x] at ey
  push_cast at id
  linarith

theorem two_pages_Z (C : Cell47 X) {v u x y : V} (hvu : X v u = 1) (hvx : X v x = 1) (hux : X u x = 1)
    (hvy : X v y = 1) (huy : X u y = 1) (hxy : x ≠ y) (dx : 9 ≤ dX X x) (dy : 9 ≤ dX X y)
    (hcross : cX X x v + cX X x u + cX X y v + cX X y u ≤ 12) :
    4 ≤ 22 - dX X v - dX X u + cX X v u := by
  have pp := page_pair C hvu hvx hux hvy huy
  rcases C.bin x y with h | h
  · have cap := C.blue x y hxy h
    rw [h] at pp; linarith
  · have cap := C.red x y h
    rw [h] at pp; linarith

theorem two_pages (C : Cell47 X) {v u : V} (h2 : 2 ≤ cX X v u) :
    ∃ x y, x ≠ y ∧ X v x = 1 ∧ X u x = 1 ∧ X v y = 1 ∧ X u y = 1 := by
  have h01 : ∀ w, X v w * X u w = 0 ∨ X v w * X u w = 1 := fun w => by
    rcases C.bin v w with p | p <;> rcases C.bin u w with q | q <;> rw [p, q] <;> norm_num
  obtain ⟨x, hx⟩ := exists_one (fun w => X v w * X u w) h01 (by simp only [cX] at h2; linarith)
  obtain ⟨y, hyx, hy⟩ := exists_other (fun w => X v w * X u w) h01 h2 x
  have g : ∀ w, X v w * X u w = 1 → X v w = 1 ∧ X u w = 1 := fun w hw => both_of C hw
  exact ⟨x, y, hyx.symm, (g x hx).1, (g x hx).2, (g y hy).1, (g y hy).2⟩

omit [DecidableEq V] in
theorem one_page (C : Cell47 X) {v u : V} (h1 : 1 ≤ cX X v u) : ∃ w, X v w = 1 ∧ X u w = 1 := by
  have h01 : ∀ w, X v w * X u w = 0 ∨ X v w * X u w = 1 := fun w => by
    rcases C.bin v w with p | p <;> rcases C.bin u w with q | q <;> rw [p, q] <;> norm_num
  obtain ⟨w, hw⟩ := exists_one (fun w => X v w * X u w) h01 h1
  exact ⟨w, (both_of C hw).1, (both_of C hw).2⟩

theorem loc_hi (C : Cell47 X) {v u : V} (hv : dX X v = 11) (h9 : ∀ w, X v w = 1 → 9 ≤ dX X w)
    (hu : X v u = 1) (du : 10 ≤ dX X u) :
    cX X v u = 0 ∨ (cX X v u = 3 ∧ dX X u = 10) := by
  have huv : X u v = 1 := by rw [C.symm]; exact hu
  have c3 := C.red v u hu
  have c0 := h_nonneg C v u
  have dmax := C.hi u

  have not1 : cX X v u ≠ 1 := by
    intro h1
    obtain ⟨w, hvw, huw⟩ := one_page C (by omega : 1 ≤ cX X v u)
    have t := tri_ie C v u w
    have r1 := C.red v w hvw
    have r2 := C.red u w huw
    have := h9 w hvw
    linarith

  have two : 2 ≤ cX X v u → cX X v u = 3 ∧ dX X u = 10 := by
    intro h2
    obtain ⟨x, y, hxy, hvx, hux, hvy, huy⟩ := two_pages C h2
    have cr : cX X x v + cX X x u + cX X y v + cX X y u ≤ 12 := by
      have := C.red x v (by rw [C.symm]; exact hvx)
      have := C.red x u (by rw [C.symm]; exact hux)
      have := C.red y v (by rw [C.symm]; exact hvy)
      have := C.red y u (by rw [C.symm]; exact huy)
      linarith
    have z := two_pages_Z C hu hvx hux hvy huy hxy (h9 x hvx) (h9 y hvy) cr
    omega
  omega

theorem loc_low (C : Cell47 X) {v x w : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    (hx : X v x = 1) (hx2 : cX X v x = 2) (hw : X v w = 1) (hxw : X x w = 1) : dX X w = 9 := by
  by_contra hne
  have dw : 10 ≤ dX X w := by have := h9 w hw; omega
  have pos : 1 ≤ cX X v w := by
    have := single_le_sum (f := fun u => X v u * X w u)
      (fun u _ => by rcases C.bin v u with p | p <;> rcases C.bin w u with q | q <;> rw [p, q] <;> norm_num)
      (mem_univ x)
    have hwx : X w x = 1 := by rw [C.symm]; exact hxw
    simp only [hx, hwx, mul_one] at this
    exact this
  rcases loc_hi C hv h9 hw dw with h | ⟨h3, d10⟩
  · omega
  ·
    have h01 : ∀ u, X v u * X w u = 0 ∨ X v u * X w u = 1 := fun u => by
      rcases C.bin v u with p | p <;> rcases C.bin w u with q | q <;> rw [p, q] <;> norm_num
    obtain ⟨y, hyx, hy⟩ := exists_other (fun u => X v u * X w u) h01 (by simp only [cX] at h3; omega) x
    have hvy : X v y = 1 := (both_of C hy).1
    have hwy : X w y = 1 := (both_of C hy).2
    have hwx : X w x = 1 := by rw [C.symm]; exact hxw
    have pp := page_pair C hw hx hwx hvy hwy
    have cxv : cX X x v = 2 := by rw [cX_comm]; exact hx2
    have r1 := C.red x w hxw
    have r2 := C.red y v (by rw [C.symm]; exact hvy)
    have r3 := C.red y w (by rw [C.symm]; exact hwy)
    have cvw : cX X v w = 3 := h3
    rcases C.bin x y with h | h
    · have cap := C.blue x y (Ne.symm hyx) h
      rw [h] at pp; linarith
    · have cap := C.red x y h
      have := h9 x hx; have := h9 y hvy
      rw [h] at pp; linarith

end Local

section Structure

variable {X}

theorem tri_free (C : Cell47 X) {v : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    {p q r : V} (hp : X v p = 1) (hq : X v q = 1) (hr : X v r = 1) (hpq : X p q = 1) (hpr : X p r = 1)
    (hqr : X q r = 1) : False := by
  have pp := page_pair C hp hq hpq hr hpr
  have s : ∀ {a b : V}, X a b = 1 → X b a = 1 := fun h => by rw [C.symm]; exact h
  have c1 := C.red q v (s hq)
  have c2 := C.red q p (s hpq)
  have c3 := C.red r v (s hr)
  have c4 := C.red r p (s hpr)
  have c5 := C.red v p hp
  have c6 := C.red q r hqr
  have := h9 p hp; have := h9 q hq; have := h9 r hr
  rw [hqr] at pp
  linarith

theorem noC4 (C : Cell47 X) {v : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    {p q s r : V} (hp : X v p = 1) (dp : dX X p = 10) (hp3 : cX X v p = 3) (hq : X v q = 1) (hs : X v s = 1)
    (hr : X v r = 1) (hpq : X p q = 1) (hps : X p s = 1) (hqr : X q r = 1) (hsr : X s r = 1) (hqs : q ≠ s)
    (hrp : r ≠ p) : False := by
  have sy : ∀ {a b : V}, X a b = 1 → X b a = 1 := fun h => by rw [C.symm]; exact h
  have qs0 : X q s = 0 := by
    rcases C.bin q s with h | h
    · exact h
    · exact (tri_free C hv h9 hp hq hs hpq hps h).elim
  have id := two_page_id X v p q s
  rw [C.card] at id
  have cap := C.blue q s hqs qs0
  have e1 : 0 ≤ eX X v p q := sum_nonneg fun w _ => trip_nonneg C q v p w
  have e2 : 0 ≤ eX X v p s := sum_nonneg fun w _ => trip_nonneg C s v p w
  have c1 := C.red q v (sy hq)
  have c2 := C.red q p (sy hpq)
  have c3 := C.red s v (sy hs)
  have c4 := C.red s p (sy hps)
  have tot : ∑ w, slack X v p q s w ≤ 0 := by push_cast at id; linarith
  have nn : ∀ w, 0 ≤ slack X v p q s w := slack_nonneg X C.symm C.bin C.diag hp hq hpq hs hps
  have one := single_le_sum (fun w _ => nn w) (mem_univ r)
  have z : slack X v p q s r = 0 := le_antisymm (one.trans tot) (nn r)
  have hrv : r ≠ v := by rintro rfl; rw [C.diag] at hr; norm_num at hr
  have := (slack_zero X C.bin z hrv hrp).1 (Or.inl hr)
  rw [hqr, hsr] at this; norm_num at this

theorem three_points (g : V → ℤ) (h01 : ∀ w, g w = 0 ∨ g w = 1) (h3 : ∑ w, g w = 3) {x : V} (hx : g x = 1) :
    ∃ a b, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ g a = 1 ∧ g b = 1 ∧ ∀ w, g w = 1 → w = x ∨ w = a ∨ w = b := by
  set F := univ.filter (fun w => g w = 1) with hF
  have e : ∑ w, g w = (F.card : ℤ) := by
    rw [hF, natCast_card_filter]
    apply sum_congr rfl; intro w _; rcases h01 w with h | h <;> simp [h]
  have c3 : F.card = 3 := by rw [e] at h3; exact_mod_cast h3
  have hxF : x ∈ F := by simp [hF, hx]
  have c2 : (F.erase x).card = 2 := by rw [card_erase_of_mem hxF, c3]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp c2
  have ha : a ∈ F.erase x := by rw [he]; simp
  have hb : b ∈ F.erase x := by rw [he]; simp
  refine ⟨a, b, hab, (mem_erase.mp ha).1, (mem_erase.mp hb).1, (mem_filter.mp (mem_erase.mp ha).2).2,
    (mem_filter.mp (mem_erase.mp hb).2).2, fun w hw => ?_⟩
  by_cases hwx : w = x
  · exact Or.inl hwx
  · have : w ∈ F.erase x := mem_erase.mpr ⟨hwx, by simp [hF, hw]⟩
    rw [he] at this
    simp at this
    rcases this with h | h <;> simp [h]

omit [DecidableEq V] in
theorem ind_ge (C : Cell47 X) (v : V) (p : V → Prop) [DecidablePred p] (T : Finset V)
    (hT : ∀ u ∈ T, X v u = 1 ∧ p u) :
    (T.card : ℤ) ≤ ∑ u, X v u * (if p u then 1 else 0) := by
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (f := fun u => X v u * (if p u then (1 : ℤ) else 0))
    (fun u _ _ => by rcases C.bin v u with a | a <;> rw [a] <;> split_ifs <;> norm_num)
  have e : ∑ u ∈ T, X v u * (if p u then (1 : ℤ) else 0) = ∑ u ∈ T, (1 : ℤ) :=
    sum_congr rfl fun u hu => by rw [(hT u hu).1, ite_eq_left (hT u hu).2]; ring
  rw [e] at le
  simpa using le

theorem root_data (C : Cell47 X) {v : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    (hk : ∃ u, X v u = 1 ∧ dX X u = 9) :
    ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) = 1098 ∧
    ∃ x y z, X v x = 1 ∧ X v y = 1 ∧ X v z = 1 ∧ y ≠ z ∧ X x y = 1 ∧ X x z = 1 ∧
      dX X x = 9 ∧ dX X y = 9 ∧ dX X z = 9 ∧ cX X v x = 2 ∧ cX X v y = 3 ∧ cX X v z = 3 ∧
      (∀ w, X v w = 1 → X x w = 1 → w = y ∨ w = z) ∧
      (∀ u, X v u = 1 → u ≠ x → u ≠ y → u ≠ z → dX X u = 10 ∧ cX X v u = 3) := by
  have hl11 : ∀ u, X v u = 1 → dX X u = 11 → cX X v u = 0 := by
    intro u hu d11
    rcases loc_hi C hv h9 hu (by omega) with h | ⟨_, h⟩
    · exact h
    · omega
  have hl10 : ∀ u, X v u = 1 → dX X u = 10 → cX X v u = 0 ∨ cX X v u = 3 := by
    intro u hu d10
    rcases loc_hi C hv h9 hu (by omega) with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hlow : ∀ x w, X v x = 1 → cX X v x = 2 → X v w = 1 → X x w = 1 → dX X w = 9 :=
    fun x w hx hx2 hw hxw => loc_low C hv h9 hx hx2 hw hxw
  obtain ⟨hsum, k3, i21, h23⟩ := step2_arith C hv h9 hk hl11 hl10 hlow
  refine ⟨hsum, ?_⟩

  obtain ⟨x, hx, hx2⟩ : ∃ x, X v x = 1 ∧ cX X v x = 2 := by
    have ne : ∑ u, X v u * (if cX X v u = 2 then (1 : ℤ) else 0) ≠ 0 := by rw [i21]; norm_num
    obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
    have a : X v u = 1 := by
      rcases C.bin v u with a | a
      · rw [a, zero_mul] at hu; exact absurd rfl hu
      · exact a
    have b : cX X v u = 2 := by
      by_contra hb; rw [ite_eq_right hb, mul_zero] at hu; exact hu rfl
    exact ⟨u, a, b⟩
  obtain ⟨y, z, hyz, hy, hz⟩ := two_points (fun w => X v w * X x w)
    (fun w => by rcases C.bin v w with a | a <;> rcases C.bin x w with b | b <;> rw [a, b] <;> norm_num) hx2
  have hvy := (both_of C hy).1
  have hxy := (both_of C hy).2
  have hvz := (both_of C hz).1
  have hxz := (both_of C hz).2
  have dy := hlow x y hx hx2 hvy hxy
  have dz := hlow x z hx hx2 hvz hxz
  have dx : dX X x = 9 := by
    have := h9 x hx; have := C.hi x
    rcases (show dX X x = 9 ∨ dX X x = 10 ∨ dX X x = 11 by omega) with e | e | e
    · exact e
    · rcases hl10 x hx e with h | h <;> omega
    · have := hl11 x hx e; omega
  have nxy : x ≠ y := by rintro rfl; rw [C.diag] at hxy; norm_num at hxy
  have nxz : x ≠ z := by rintro rfl; rw [C.diag] at hxz; norm_num at hxz

  have only : ∀ w, X v w = 1 → X x w = 1 → w = y ∨ w = z := by
    intro w hw hxw
    by_contra hn
    push Not at hn
    have h01 : ∀ u, X v u * X x u = 0 ∨ X v u * X x u = 1 := fun u => by
      rcases C.bin v u with a | a <;> rcases C.bin x u with b | b <;> rw [a, b] <;> norm_num
    have le := sum_le_sum_of_subset_of_nonneg (subset_univ ({w, y, z} : Finset V))
      (f := fun u => X v u * X x u) (fun u _ _ => by rcases h01 u with h | h <;> omega)
    rw [sum_insert (by simp [hn.1, hn.2]), sum_insert (by simp [hyz]), sum_singleton] at le
    simp only [hw, hxw, hvy, hxy, hvz, hxz, mul_one] at le
    have : ∑ u, X v u * X x u = 2 := hx2
    linarith

  have notnine : ∀ u, X v u = 1 → u ≠ x → u ≠ y → u ≠ z → dX X u ≠ 9 := by
    intro u hu ux uy uz d9
    have := ind_ge C v (fun u => dX X u = 9) {u, x, y, z} (by
      intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨hu, d9⟩
      · exact ⟨hx, dx⟩
      · exact ⟨hvy, dy⟩
      · exact ⟨hvz, dz⟩)
    rw [card_insert_of_notMem (by simp [ux, uy, uz]), card_insert_of_notMem (by simp [nxy, nxz]),
      card_insert_of_notMem (by simp [hyz]), card_singleton] at this
    omega
  have nottwo : ∀ u, X v u = 1 → u ≠ x → cX X v u ≠ 2 := by
    intro u hu ux h2
    have := ind_ge C v (fun u => cX X v u = 2) {u, x} (by
      intro w hw; simp at hw
      rcases hw with rfl | rfl
      · exact ⟨hu, h2⟩
      · exact ⟨hx, hx2⟩)
    rw [card_insert_of_notMem (by simp [ux]), card_singleton] at this
    omega
  have hy3 : cX X v y = 3 := by
    rcases h23 y hvy with h | h
    · exact absurd h (nottwo y hvy (Ne.symm nxy))
    · exact h
  have hz3 : cX X v z = 3 := by
    rcases h23 z hvz with h | h
    · exact absurd h (nottwo z hvz (Ne.symm nxz))
    · exact h
  refine ⟨x, y, z, hx, hvy, hvz, hyz, hxy, hxz, dx, dy, dz, hx2, hy3, hz3, only, ?_⟩
  intro u hu ux uy uz
  have := h9 u hu; have := C.hi u
  have n9 := notnine u hu ux uy uz
  have hu23 := h23 u hu
  have n2 := nottwo u hu ux
  rcases loc_hi C hv h9 hu (by omega) with h | ⟨h3, d10⟩
  · omega
  · exact ⟨d10, h3⟩

end Structure

section Gram2

variable {X}

theorem gram_contra_le (v : V) (q : Fin 6 → V)
    (hQ : ∀ i j, (i = j → xM X v (q i) (q j) = gramQ i j) ∧
      (tvec i * tvec j < 0 → gramQ i j ≤ xM X v (q i) (q j)) ∧
      (i ≠ j → 0 < tvec i * tvec j → xM X v (q i) (q j) ≤ gramQ i j)) : False := by
  have h := gram_nonneg tvec (fun p w => miss X v (q p) w)
  have le : ∑ p, ∑ r, tvec p * tvec r * ∑ w, miss X v (q p) w * miss X v (q r) w ≤
      ∑ p, ∑ r, tvec p * tvec r * gramQ p r := by
    apply sum_le_sum; intro p _; apply sum_le_sum; intro r _
    have e : ∑ w, miss X v (q p) w * miss X v (q r) w = xM X v (q p) (q r) := rfl
    rw [e]
    have ht : tvec p * tvec r = 1 ∨ tvec p * tvec r = -1 := by fin_cases p <;> fin_cases r <;> decide
    by_cases hpr : p = r
    · rw [(hQ p r).1 hpr]
    · rcases ht with h1 | h1
      · rw [h1]; have := (hQ p r).2.2 hpr (by rw [h1]; norm_num); linarith
      · rw [h1]; have := (hQ p r).2.1 (by rw [h1]; norm_num); linarith
  rw [gram_value] at le
  linarith

end Gram2

section Assemble

variable {X}

theorem xM_comm (v u u' : V) : xM X v u u' = xM X v u' u := by
  simp only [xM]; exact sum_congr rfl (fun w _ => mul_comm _ _)

theorem xM_diag (C : Cell47 X) (v u : V) : xM X v u u = sM X v u := by
  simp only [xM, sM]; apply sum_congr rfl; intro w _
  rcases miss01 X C.bin v u w with h | h <;> rw [h] <;> norm_num

theorem xM_val (C : Cell47 X) {v u u' : V} (hv : dX X v = 11)
    (hsum : ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) = 1098)
    (hu : X v u = 1) (hu' : X v u' = 1) (hne : u ≠ u') :
    xM X v u u' = dX X u + dX X u' - 25 + X u u' * (17 - dX X u - dX X u') - cH X v u u' + sM X v u +
      sM X v u' := by
  have e := local_codeg X C.bin C.symm C.diag hu hu'
  rw [yv_sum C hv] at e
  have s := saturate C hv hsum hu hu' hne
  linarith

omit [DecidableEq V] in
theorem trip01 (C : Cell47 X) (a b c w : V) : X a w * X b w * X c w = 0 ∨ X a w * X b w * X c w = 1 := by
  rcases C.bin a w with p | p <;> rcases C.bin b w with q | q <;> rcases C.bin c w with r | r <;>
    rw [p, q, r] <;> norm_num

omit [DecidableEq V] in
theorem trip_of (C : Cell47 X) {a b c w : V} (h : X a w * X b w * X c w = 1) : X a w = 1 ∧ X b w = 1 ∧ X c w = 1 := by
  rcases C.bin a w with p | p <;> rcases C.bin b w with q | q <;> rcases C.bin c w with r | r <;>
    rw [p, q, r] at h <;> norm_num at h
  exact ⟨p, q, r⟩

omit [DecidableEq V] in
theorem cH_zero (C : Cell47 X) {v u u' : V} (h : ∀ w, X v w = 1 → X u w = 1 → X u' w = 1 → False) :
    cH X v u u' = 0 := by
  apply sum_eq_zero; intro w _
  rcases trip01 C v u u' w with e | e
  · exact e
  · obtain ⟨p, q, r⟩ := trip_of C e; exact (h w p q r).elim

theorem cH_le_one (C : Cell47 X) {v u u' : V}
    (h : ∀ w w', w ≠ w' → X v w = 1 → X u w = 1 → X u' w = 1 → X v w' = 1 → X u w' = 1 → X u' w' = 1 → False) :
    cH X v u u' ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw⟩ := exists_one (fun w => X v w * X u w * X u' w) (fun w => trip01 C v u u' w) (by
    simp only [cH] at hc; linarith)
  obtain ⟨w', hw'w, hw'⟩ := exists_other (fun w => X v w * X u w * X u' w) (fun w => trip01 C v u u' w) (by
    simp only [cH] at hc; linarith) w
  obtain ⟨a1, a2, a3⟩ := trip_of C hw
  obtain ⟨b1, b2, b3⟩ := trip_of C hw'
  exact h w w' (Ne.symm hw'w) a1 a2 a3 b1 b2 b3

omit [DecidableEq V] in
theorem cH_ge_one (C : Cell47 X) {v u u' w : V} (h1 : X v w = 1) (h2 : X u w = 1) (h3 : X u' w = 1) :
    1 ≤ cH X v u u' := by
  have := single_le_sum (f := fun w => X v w * X u w * X u' w) (fun w _ => trip_nonneg C v u u' w) (mem_univ w)
  simp only [h1, h2, h3, mul_one] at this
  exact this

def fr (Y : V → V → ℤ) (v p w : V) : ℤ :=
  Y v w * (if w = p then 0 else 1) * (1 - Y p w) * (if cH Y v p w = 0 then 1 else 0)

omit [DecidableEq V] in
theorem cH_nonneg (C : Cell47 X) (v p w : V) : 0 ≤ cH X v p w :=
  sum_nonneg fun t _ => trip_nonneg C v p w t

omit [DecidableEq V] in
theorem cH_comm (v p w : V) : cH X v p w = cH X v w p := by
  simp only [cH]; exact sum_congr rfl fun t _ => by ring

theorem row_off (C : Cell47 X) (v p t : V) :
    ∑ w, X v w * (if w = p then 0 else 1) * X w t = cX X v t - X v p * X p t := by
  have h : ∀ w, X v w * (if w = p then 0 else 1) * X w t =
      X v w * X t w - (if w = p then X v w * X t w else 0) := by
    intro w; rw [C.symm w t]; split_ifs <;> ring
  rw [sum_congr rfl (fun w _ => h w), sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [C.symm p t]; rfl

theorem cH_row (C : Cell47 X) {v p : V} (hp : X v p = 1) :
    ∑ w, X v w * (if w = p then 0 else 1) * cH X v p w = ∑ t, X v t * X p t * (cX X v t - 1) := by
  have e1 : ∀ w, X v w * (if w = p then 0 else 1) * cH X v p w =
      ∑ t, X v t * X p t * (X v w * (if w = p then 0 else 1) * X w t) := by
    intro w; simp only [cH, mul_sum]; apply sum_congr rfl; intro t _; ring
  rw [sum_congr rfl (fun w _ => e1 w), sum_comm]
  apply sum_congr rfl; intro t _
  rw [← mul_sum, row_off C v p t, hp]
  rcases C.bin p t with h | h <;> rw [h] <;> ring

theorem nonnb_count (C : Cell47 X) {v p : V} (hv : dX X v = 11) (hp : X v p = 1) :
    ∑ w, X v w * (if w = p then 0 else 1) * (1 - X p w) = 10 - cX X v p := by
  have h : ∀ w, X v w * (if w = p then 0 else 1) * (1 - X p w) =
      X v w - X v w * X p w - (if w = p then X v w * (1 - X p w) else 0) := by
    intro w; split_ifs <;> ring
  rw [sum_congr rfl (fun w _ => h w), sum_sub_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hp, C.diag]
  have e : ∑ w, X v w = 11 := hv
  rw [e]; simp only [cX]; ring

theorem far_ge_term (C : Cell47 X) {v p : V} (w : V) :
    X v w * (if w = p then 0 else 1) * (1 - X p w) ≤
      fr X v p w + X v w * (if w = p then 0 else 1) * cH X v p w := by
  unfold fr
  have hc := cH_nonneg C v p w
  by_cases e : w = p
  · subst e; simp
  rcases C.bin v w with a | a
  · rw [a]; simp
  · simp only [e, ↓reduceIte, a]
    rcases C.bin p w with b | b <;> rw [b] <;> split_ifs <;> omega

theorem far_le_term (C : Cell47 X) {v p : V}
    (h1 : ∀ w, X v w = 1 → w ≠ p → cH X v p w ≤ 1) (h0 : ∀ w, X v w = 1 → X p w = 1 → cH X v p w = 0)
    (w : V) :
    fr X v p w + X v w * (if w = p then 0 else 1) * cH X v p w ≤
      X v w * (if w = p then 0 else 1) * (1 - X p w) := by
  unfold fr
  have hc := cH_nonneg C v p w
  by_cases e : w = p
  · subst e; simp
  rcases C.bin v w with a | a
  · rw [a]; simp
  · have u1 := h1 w a e
    simp only [e, ↓reduceIte, a]
    rcases C.bin p w with b | b
    · rw [b]; split_ifs <;> omega
    · rw [b, h0 w a b]; simp

theorem far_ge (C : Cell47 X) {v p : V} (hv : dX X v = 11) (hp : X v p = 1) :
    10 - cX X v p - ∑ t, X v t * X p t * (cX X v t - 1) ≤ ∑ w, fr X v p w := by
  have s := sum_le_sum (fun w (_ : w ∈ univ) => far_ge_term C (v := v) (p := p) w)
  rw [sum_add_distrib, nonnb_count C hv hp, cH_row C hp] at s
  linarith

theorem far_le (C : Cell47 X) {v p : V} (hv : dX X v = 11) (hp : X v p = 1)
    (h1 : ∀ w, X v w = 1 → w ≠ p → cH X v p w ≤ 1) (h0 : ∀ w, X v w = 1 → X p w = 1 → cH X v p w = 0) :
    ∑ w, fr X v p w ≤ 10 - cX X v p - ∑ t, X v t * X p t * (cX X v t - 1) := by
  have s := sum_le_sum (fun w (_ : w ∈ univ) => far_le_term C h1 h0 w)
  rw [sum_add_distrib, nonnb_count C hv hp, cH_row C hp] at s
  linarith

theorem fr_le_one (C : Cell47 X) (v p w : V) : fr X v p w ≤ 1 := by
  unfold fr
  rcases C.bin v w with a | a <;> rcases C.bin p w with b | b <;> rw [a, b] <;> split_ifs <;> norm_num

theorem fr_nonneg (C : Cell47 X) (v p w : V) : 0 ≤ fr X v p w := by
  unfold fr
  rcases C.bin v w with a | a <;> rcases C.bin p w with b | b <;> rw [a, b] <;> split_ifs <;> norm_num

theorem fr_ne (C : Cell47 X) {v p w : V} (h : fr X v p w ≠ 0) :
    X v w = 1 ∧ w ≠ p ∧ X p w = 0 ∧ cH X v p w = 0 := by
  unfold fr at h
  by_cases e : w = p
  · subst e; simp at h
  by_cases f : cH X v p w = 0
  · rcases C.bin v w with a | a
    · rw [a] at h; simp at h
    · rcases C.bin p w with b | b
      · exact ⟨a, e, b, f⟩
      · rw [b] at h; simp at h
  · simp [f] at h

theorem sum3 (g : V → ℤ) {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ t, t ≠ p → t ≠ q → t ≠ r → g t = 0) : ∑ t, g t = g p + g q + g r := by
  rw [← sum_subset (subset_univ {p, q, r}) (fun t _ ht => by
    simp only [mem_insert, mem_singleton, not_or] at ht
    exact h t ht.1 ht.2.1 ht.2.2)]
  rw [sum_insert (by simp [hpq, hpr]), sum_insert (by simp [hqr]), sum_singleton]; ring

theorem noAB (C : Cell47 X) {v : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    {x y z a b c d : V} (hx : X v x = 1) (hy : X v y = 1) (ha : X v a = 1) (hb : X v b = 1)
    (hxy : X x y = 1) (hxz : X x z = 1) (hx2 : cX X v x = 2) (hy3 : cX X v y = 3)
    (onlyx : ∀ w, X v w = 1 → X x w = 1 → w = y ∨ w = z)
    (hya : X y a = 1) (hyb : X y b = 1) (onlyy : ∀ w, X v w = 1 → X y w = 1 → w = x ∨ w = a ∨ w = b)
    (onlyz : ∀ w, X v w = 1 → X z w = 1 → w = x ∨ w = c ∨ w = d)
    (high : ∀ u, X v u = 1 → u ≠ x → u ≠ y → u ≠ z → dX X u = 10 ∧ cX X v u = 3)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hA3 : cX X v a = 3) (hB3 : cX X v b = 3) :
    X a c = 0 := by
  have sy : ∀ {p q : V}, X p q = 1 → X q p = 1 := fun h => by rw [C.symm]; exact h
  rcases C.bin a c with h0 | hac
  · exact h0
  exfalso

  have zY : ∀ t, t ≠ x → t ≠ a → t ≠ b → X v t * X y t * (cX X v t - 1) = 0 := by
    intro t t1 t2 t3
    rcases C.bin v t with p | p
    · rw [p]; ring
    rcases C.bin y t with q | q
    · rw [q]; ring
    rcases onlyy t p q with e | e | e <;> contradiction
  have e3 : ∑ t, X v t * X y t * (cX X v t - 1) =
      X v x * X y x * (cX X v x - 1) + X v a * X y a * (cX X v a - 1) + X v b * X y b * (cX X v b - 1) :=
    sum3 _ (Ne.symm hax) (Ne.symm hbx) hab zY
  have sY : ∑ t, X v t * X y t * (cX X v t - 1) = 5 := by
    rw [e3, hx, sy hxy, hx2, ha, hya, hA3, hb, hyb, hB3]; norm_num
  have fY := far_ge C hv hy
  rw [hy3, sY] at fY

  have split := add_sum_erase univ (fr X v y) (mem_univ d)
  have fd := fr_le_one C v y d
  have ne : ∑ w ∈ univ.erase d, fr X v y w ≠ 0 := by
    intro h0; rw [h0] at split; linarith
  obtain ⟨w, hwd, hw0⟩ := exists_ne_zero_of_sum_ne_zero ne
  have hwd' : w ≠ d := (mem_erase.mp hwd).1
  obtain ⟨hw, wy, yw0, cyw⟩ := fr_ne C hw0
  have wx : w ≠ x := by rintro rfl; rw [sy hxy] at yw0; norm_num at yw0
  have wz : w ≠ z := by
    rintro rfl; have := cH_ge_one C hx (sy hxy) (sy hxz); rw [cyw] at this; norm_num at this
  have wc : w ≠ c := by
    rintro rfl; have := cH_ge_one C ha hya (sy hac); rw [cyw] at this; norm_num at this
  have xw0 : X x w = 0 := by
    rcases C.bin x w with h | h
    · exact h
    · rcases onlyx w hw h with e | e
      · exact absurd e wy
      · exact absurd e wz
  have zw0 : X z w = 0 := by
    rcases C.bin z w with h | h
    · exact h
    · rcases onlyz w hw h with e | e | e
      · exact absurd e wx
      · exact absurd e wc
      · exact absurd e hwd'
  obtain ⟨dW, hW3⟩ := high w hw wx wy wz

  have sW : ∑ t, X v t * X w t * (cX X v t - 1) = 6 := by
    have e : ∀ t, X v t * X w t * (cX X v t - 1) = 2 * (X v t * X w t) := by
      intro t
      rcases C.bin v t with p | p
      · rw [p]; ring
      rcases C.bin w t with q | q
      · rw [q]; ring
      have tx : t ≠ x := fun e => by rw [e] at q; have := C.symm w x; omega
      have ty : t ≠ y := fun e => by rw [e] at q; have := C.symm w y; omega
      have tz : t ≠ z := fun e => by rw [e] at q; have := C.symm w z; omega
      rw [p, q, (high t p tx ty tz).2]; ring
    rw [sum_congr rfl (fun t _ => e t), ← mul_sum]
    have : ∑ t, X v t * X w t = 3 := hW3
    rw [this]; norm_num
  have g1 : ∀ u, X v u = 1 → u ≠ w → cH X v w u ≤ 1 := fun u hu uw =>
    cH_le_one C fun t t' hne ht k1 k2 ht' k1' k2' =>
      noC4 C hv h9 hw dW hW3 ht ht' hu k1 k1' (sy k2) (sy k2') hne uw
  have g0 : ∀ u, X v u = 1 → X w u = 1 → cH X v w u = 0 := fun u hu hwu =>
    cH_zero C fun t ht k1 k2 => tri_free C hv h9 hw hu ht hwu k1 k2
  have fW := far_le C hv hw g1 g0
  rw [hW3, sW] at fW

  have cwx : cH X v w x = 0 := cH_zero C fun t ht k1 k2 => by
    rcases onlyx t ht k2 with e | e
    · rw [e] at k1; have := C.symm w y; omega
    · rw [e] at k1; have := C.symm w z; omega
  have fx : fr X v w x = 1 := by
    have : X w x = 0 := by rw [C.symm]; exact xw0
    simp [fr, hx, Ne.symm wx, this, cwx]
  have fy : fr X v w y = 1 := by
    have : X w y = 0 := by rw [C.symm]; exact yw0
    have c0 : cH X v w y = 0 := by rw [cH_comm]; exact cyw
    simp [fr, hy, Ne.symm wy, this, c0]
  have nxy : x ≠ y := fun e => by rw [e, C.diag] at hxy; norm_num at hxy
  have two := sum_le_sum_of_subset_of_nonneg (subset_univ {x, y}) (f := fr X v w)
    (fun t _ _ => fr_nonneg C v w t)
  rw [sum_pair nxy, fx, fy] at two
  linarith

theorem k1_false (C : Cell47 X) {v : V} (hv : dX X v = 11) (h9 : ∀ u, X v u = 1 → 9 ≤ dX X u)
    (hk : ∃ u, X v u = 1 ∧ dX X u = 9) : False := by
  obtain ⟨hsum, x, y, z, hx, hy, hz, hyz, hxy, hxz, dx, dy, dz, hx2, hy3, hz3, onlyx, high⟩ := root_data C hv h9 hk
  have sy : ∀ {p q : V}, X p q = 1 → X q p = 1 := fun h => by rw [C.symm]; exact h
  have g01 : ∀ (p : V) (w : V), X v w * X p w = 0 ∨ X v w * X p w = 1 := fun p w => by
    rcases C.bin v w with a | a <;> rcases C.bin p w with b | b <;> rw [a, b] <;> norm_num
  obtain ⟨a, b, hab, hax, hbx, ga, gb, onlyy'⟩ := three_points (fun w => X v w * X y w) (g01 y) hy3
    (x := x) (by simp only [hx, sy hxy, mul_one])
  obtain ⟨c, d, hcd, hcx, hdx, gc, gd, onlyz'⟩ := three_points (fun w => X v w * X z w) (g01 z) hz3
    (x := x) (by simp only [hx, sy hxz, mul_one])
  have ha := (both_of C ga).1; have hya := (both_of C ga).2
  have hb := (both_of C gb).1; have hyb := (both_of C gb).2
  have hc := (both_of C gc).1; have hzc := (both_of C gc).2
  have hd := (both_of C gd).1; have hzd := (both_of C gd).2
  have onlyy : ∀ w, X v w = 1 → X y w = 1 → w = x ∨ w = a ∨ w = b := fun w h1 h2 =>
    onlyy' w (by simp only [h1, h2, mul_one])
  have onlyz : ∀ w, X v w = 1 → X z w = 1 → w = x ∨ w = c ∨ w = d := fun w h1 h2 =>
    onlyz' w (by simp only [h1, h2, mul_one])

  have yz0 : X y z = 0 := by
    rcases C.bin y z with h | h
    · exact h
    · exact (tri_free C hv h9 hx hy hz hxy hxz h).elim
  have ne_of_adj : ∀ {p q : V}, X p q = 1 → p ≠ q := fun h e => by subst e; rw [C.diag] at h; norm_num at h
  have nxy := ne_of_adj hxy; have nxz := ne_of_adj hxz
  have nya := ne_of_adj hya; have nyb := ne_of_adj hyb; have nzc := ne_of_adj hzc; have nzd := ne_of_adj hzd
  have naz : a ≠ z := by rintro rfl; rw [hya] at yz0; norm_num at yz0
  have nbz : b ≠ z := by rintro rfl; rw [hyb] at yz0; norm_num at yz0
  have ncy : c ≠ y := by rintro rfl; rw [C.symm, hzc] at yz0; norm_num at yz0
  have ndy : d ≠ y := by rintro rfl; rw [C.symm, hzd] at yz0; norm_num at yz0
  have hiA := high a ha hax (Ne.symm nya) naz
  have hiB := high b hb hbx (Ne.symm nyb) nbz
  have hiC := high c hc hcx ncy (Ne.symm nzc)
  have hiD := high d hd hdx ndy (Ne.symm nzd)

  have disj : ∀ p, X y p = 1 → X z p = 1 → X v p = 1 → p ≠ x → False := by
    intro p h1 h2 hp px
    have py : p ≠ y := Ne.symm (ne_of_adj h1)
    have pz : p ≠ z := Ne.symm (ne_of_adj h2)
    have hi := high p hp px py pz
    exact noC4 C hv h9 hp hi.1 hi.2 hy hz hx (sy h1) (sy h2) (sy hxy) (sy hxz) hyz (Ne.symm px)
  have hac : a ≠ c := by rintro rfl; exact disj a hya hzc ha hax
  have had : a ≠ d := by rintro rfl; exact disj a hya hzd ha hax
  have hbc : b ≠ c := by rintro rfl; exact disj b hyb hzc hb hbx
  have hbd : b ≠ d := by rintro rfl; exact disj b hyb hzd hb hbx

  have onlyz' : ∀ w, X v w = 1 → X z w = 1 → w = x ∨ w = d ∨ w = c := fun w h1 h2 => by
    rcases onlyz w h1 h2 with h | h | h <;> simp [h]
  have onlyy' : ∀ w, X v w = 1 → X y w = 1 → w = x ∨ w = b ∨ w = a := fun w h1 h2 => by
    rcases onlyy w h1 h2 with h | h | h <;> simp [h]
  have eAC : X a c = 0 := noAB C hv h9 hx hy ha hb hxy hxz hx2 hy3 onlyx hya hyb onlyy onlyz high hab hax hbx
    hiA.2 hiB.2
  have eAD : X a d = 0 := noAB C hv h9 hx hy ha hb hxy hxz hx2 hy3 onlyx hya hyb onlyy onlyz' high hab hax hbx
    hiA.2 hiB.2
  have eBC : X b c = 0 := noAB C hv h9 hx hy hb ha hxy hxz hx2 hy3 onlyx hyb hya onlyy' onlyz high (Ne.symm hab)
    hbx hax hiB.2 hiA.2
  have eBD : X b d = 0 := noAB C hv h9 hx hy hb ha hxy hxz hx2 hy3 onlyx hyb hya onlyy' onlyz' high (Ne.symm hab)
    hbx hax hiB.2 hiA.2

  have xn : ∀ p, X v p = 1 → p ≠ y → p ≠ z → X x p = 0 := by
    intro p hp py pz
    rcases C.bin x p with h | h
    · exact h
    · rcases onlyx p hp h with e | e <;> contradiction

  have cYA : cH X v y a = 0 := cH_zero C fun w hw h1 h2 => tri_free C hv h9 hy ha hw hya h1 h2
  have cYB : cH X v y b = 0 := cH_zero C fun w hw h1 h2 => tri_free C hv h9 hy hb hw hyb h1 h2
  have cZC : cH X v z c = 0 := cH_zero C fun w hw h1 h2 => tri_free C hv h9 hz hc hw hzc h1 h2
  have cZD : cH X v z d = 0 := cH_zero C fun w hw h1 h2 => tri_free C hv h9 hz hd hw hzd h1 h2
  have cAB : 1 ≤ cH X v a b := cH_ge_one C hy (sy hya) (sy hyb)
  have cCD : 1 ≤ cH X v c d := cH_ge_one C hz (sy hzc) (sy hzd)
  have cYZ : cH X v y z ≤ 1 := cH_le_one C fun w w' hne hw h1 h2 hw' h1' h2' => by
    have e1 : w = x := by
      rcases onlyy w hw h1 with e | e | e
      · exact e
      · subst e; exact (disj w h1 h2 hw hax).elim
      · subst e; exact (disj w h1 h2 hw hbx).elim
    have e2 : w' = x := by
      rcases onlyy w' hw' h1' with e | e | e
      · exact e
      · subst e; exact (disj w' h1' h2' hw' hax).elim
      · subst e; exact (disj w' h1' h2' hw' hbx).elim
    exact hne (e1.trans e2.symm)
  have cross0 : ∀ p q, X v p = 1 → X v q = 1 → (∀ w, X v w = 1 → X p w = 1 → w = x ∨ w = a ∨ w = b) →
      X x q = 0 → X a q = 0 → X b q = 0 → cH X v p q = 0 := by
    intro p q _ _ onlyp hxq haq hbq
    apply cH_zero C; intro w hw h1 h2
    rcases onlyp w hw h1 with e | e | e <;> subst e
    · rw [C.symm, hxq] at h2; norm_num at h2
    · rw [C.symm, haq] at h2; norm_num at h2
    · rw [C.symm, hbq] at h2; norm_num at h2
  have cYC : cH X v y c = 0 := cross0 y c hy hc onlyy (xn c hc ncy (Ne.symm nzc)) eAC eBC
  have cYD : cH X v y d = 0 := cross0 y d hy hd onlyy (xn d hd ndy (Ne.symm nzd)) eAD eBD
  have cross0' : ∀ p q, X v p = 1 → X v q = 1 → (∀ w, X v w = 1 → X q w = 1 → w = x ∨ w = c ∨ w = d) →
      X p x = 0 → X p c = 0 → X p d = 0 → cH X v p q = 0 := by
    intro p q _ _ onlyq hpx hpc hpd
    apply cH_zero C; intro w hw h1 h2
    rcases onlyq w hw h2 with e | e | e <;> subst e
    · rw [hpx] at h1; norm_num at h1
    · rw [hpc] at h1; norm_num at h1
    · rw [hpd] at h1; norm_num at h1
  have cAZ : cH X v a z = 0 :=
    cross0' a z ha hz onlyz (by rw [C.symm]; exact xn a ha (Ne.symm nya) naz) eAC eAD
  have cBZ : cH X v b z = 0 :=
    cross0' b z hb hz onlyz (by rw [C.symm]; exact xn b hb (Ne.symm nyb) nbz) eBC eBD
  have c4 : ∀ p q, X v p = 1 → p ≠ x → p ≠ y → p ≠ z → X v q = 1 → q ≠ p → cH X v p q ≤ 1 := by
    intro p q hp px py pz hq qp
    have hi := high p hp px py pz
    exact cH_le_one C fun w w' hne hw h1 h2 hw' h1' h2' =>
      noC4 C hv h9 hp hi.1 hi.2 hw hw' hq h1 h1' (sy h2) (sy h2') hne qp
  have cAC := c4 a c ha hax (Ne.symm nya) naz hc (Ne.symm hac)
  have cAD := c4 a d ha hax (Ne.symm nya) naz hd (Ne.symm had)
  have cBC := c4 b c hb hbx (Ne.symm nyb) nbz hc (Ne.symm hbc)
  have cBD := c4 b d hb hbx (Ne.symm nyb) nbz hd (Ne.symm hbd)

  have sY : sM X v y = 5 := by rw [sM_eq C hv hy, dy, hy3]; norm_num
  have sZ : sM X v z = 5 := by rw [sM_eq C hv hz, dz, hz3]; norm_num
  have sA : sM X v a = 4 := by rw [sM_eq C hv ha, hiA.1, hiA.2]; norm_num
  have sB : sM X v b = 4 := by rw [sM_eq C hv hb, hiB.1, hiB.2]; norm_num
  have sC : sM X v c = 4 := by rw [sM_eq C hv hc, hiC.1, hiC.2]; norm_num
  have sD : sM X v d = 4 := by rw [sM_eq C hv hd, hiD.1, hiD.2]; norm_num

  have fYA : xM X v y a ≤ 1 := by rw [xM_val C hv hsum hy ha nya, dy, hiA.1, hya, sY, sA]; linarith
  have fYB : xM X v y b ≤ 1 := by rw [xM_val C hv hsum hy hb nyb, dy, hiB.1, hyb, sY, sB]; linarith
  have fAB : xM X v a b ≤ 2 := by
    have : X a b = 0 := by
      rcases C.bin a b with h | h
      · exact h
      · exact (tri_free C hv h9 hy ha hb hya hyb h).elim
    rw [xM_val C hv hsum ha hb hab, hiA.1, hiB.1, this, sA, sB]; linarith
  have fZC : xM X v z c ≤ 1 := by rw [xM_val C hv hsum hz hc nzc, dz, hiC.1, hzc, sZ, sC]; linarith
  have fZD : xM X v z d ≤ 1 := by rw [xM_val C hv hsum hz hd nzd, dz, hiD.1, hzd, sZ, sD]; linarith
  have fCD : xM X v c d ≤ 2 := by
    have : X c d = 0 := by
      rcases C.bin c d with h | h
      · exact h
      · exact (tri_free C hv h9 hz hc hd hzc hzd h).elim
    rw [xM_val C hv hsum hc hd hcd, hiC.1, hiD.1, this, sC, sD]; linarith
  have fYZ : 2 ≤ xM X v y z := by rw [xM_val C hv hsum hy hz hyz, dy, dz, yz0, sY, sZ]; linarith
  have yc0 : X y c = 0 := by
    rcases C.bin y c with h | h
    · exact h
    · rcases onlyy c hc h with e | e | e
      · exact absurd e hcx
      · exact absurd e.symm hac
      · exact absurd e.symm hbc
  have yd0 : X y d = 0 := by
    rcases C.bin y d with h | h
    · exact h
    · rcases onlyy d hd h with e | e | e
      · exact absurd e hdx
      · exact absurd e.symm had
      · exact absurd e.symm hbd
  have az0 : X a z = 0 := by
    rcases C.bin a z with h | h
    · exact h
    · rcases onlyz a ha (sy h) with e | e | e
      · exact absurd e hax
      · exact absurd e hac
      · exact absurd e had
  have bz0 : X b z = 0 := by
    rcases C.bin b z with h | h
    · exact h
    · rcases onlyz b hb (sy h) with e | e | e
      · exact absurd e hbx
      · exact absurd e hbc
      · exact absurd e hbd
  have fYC : 3 ≤ xM X v y c := by rw [xM_val C hv hsum hy hc (Ne.symm ncy), dy, hiC.1, yc0, sY, sC]; linarith
  have fYD : 3 ≤ xM X v y d := by rw [xM_val C hv hsum hy hd (Ne.symm ndy), dy, hiD.1, yd0, sY, sD]; linarith
  have fAZ : 3 ≤ xM X v a z := by rw [xM_val C hv hsum ha hz naz, hiA.1, dz, az0, sA, sZ]; linarith
  have fBZ : 3 ≤ xM X v b z := by rw [xM_val C hv hsum hb hz nbz, hiB.1, dz, bz0, sB, sZ]; linarith
  have fAC : 2 ≤ xM X v a c := by rw [xM_val C hv hsum ha hc hac, hiA.1, hiC.1, eAC, sA, sC]; linarith
  have fAD : 2 ≤ xM X v a d := by rw [xM_val C hv hsum ha hd had, hiA.1, hiD.1, eAD, sA, sD]; linarith
  have fBC : 2 ≤ xM X v b c := by rw [xM_val C hv hsum hb hc hbc, hiB.1, hiC.1, eBC, sB, sC]; linarith
  have fBD : 2 ≤ xM X v b d := by rw [xM_val C hv hsum hb hd hbd, hiB.1, hiD.1, eBD, sB, sD]; linarith
  have dY : xM X v y y = 5 := by rw [xM_diag C, sY]
  have dZ : xM X v z z = 5 := by rw [xM_diag C, sZ]
  have dA : xM X v a a = 4 := by rw [xM_diag C, sA]
  have dB : xM X v b b = 4 := by rw [xM_diag C, sB]
  have dC : xM X v c c = 4 := by rw [xM_diag C, sC]
  have dD : xM X v d d = 4 := by rw [xM_diag C, sD]
  have sw : ∀ p q, xM X v p q = xM X v q p := fun p q => xM_comm v p q
  apply gram_contra_le v ![y, a, b, z, c, d]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gramQ, tvec] <;>
    first
    | linarith [sw y a, sw y b, sw a b, sw z c, sw z d, sw c d, sw y z, sw y c, sw y d, sw a z, sw b z,
        sw a c, sw a d, sw b c, sw b d]

end Assemble

def mI (Y : V → V → ℤ) (v w t : V) : ℤ := Y v t * miss Y v t w

def jI (Y : V → V → ℤ) (v w t : V) : ℤ := ∑ x, mI Y v w x * Y t x

def WI (Y : V → V → ℤ) (v z w t : V) : ℤ := Y v t * (1 - mI Y v w t) * (if t = z then 0 else 1)

section K0

variable {X}

theorem k0_root (C : Cell47 X) {v : V} (hv : dX X v = 11) (h10 : ∀ u, X v u = 1 → 10 ≤ dX X u) :
    ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) = 1098 ∧
    ∃ z, X v z = 1 ∧ cX X v z = 0 ∧ dX X z = 11 ∧
      ∀ u, X v u = 1 → u ≠ z → cX X v u = 3 ∧ dX X u = 10 := by
  have h9 : ∀ u, X v u = 1 → 9 ≤ dX X u := fun u hu => by have := h10 u hu; omega
  have loc : ∀ u, X v u = 1 → cX X v u = 0 ∨ (cX X v u = 3 ∧ dX X u = 10) :=
    fun u hu => loc_hi C hv h9 hu (h10 u hu)
  have tw : ∀ u, 0 ≤ X v u * (264 + 13 * cX X v u -
      3 * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2)) := by
    intro u
    rcases C.bin v u with a | a
    · rw [a]; norm_num
    · rw [a, one_mul]
      have := C.hi u
      rcases loc u a with h | ⟨h, d⟩
      · rw [h]; nlinarith
      · rw [h, d]; norm_num
  have ind : ∀ u, X v u * cX X v u = 3 * X v u - 3 * (X v u * (if cX X v u = 0 then 1 else 0)) := by
    intro u
    rcases C.bin v u with a | a
    · rw [a]; ring
    · rcases loc u a with h | ⟨h, _⟩ <;> simp [a, h]
  have tot : ∑ u, X v u * (264 + 13 * cX X v u -
      3 * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2)) =
      264 * ∑ u, X v u + 13 * ∑ u, X v u * cX X v u -
        3 * ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _; ring
  have deg : ∑ u, X v u = 11 := hv
  have hsH : ∑ u, X v u * cX X v u = 33 - 3 * ∑ u, X v u * (if cX X v u = 0 then 1 else 0) := by
    rw [sum_congr rfl (fun u _ => ind u), sum_sub_distrib, ← mul_sum, ← mul_sum, deg]; ring
  have nonneg := sum_nonneg (fun u (_ : u ∈ univ) => tw u)
  rw [tot, deg] at nonneg
  have lb := sum146 C hv
  obtain ⟨r, hr⟩ := h_sum_even C v
  have n01 : ∀ u, X v u * (if cX X v u = 0 then (1 : ℤ) else 0) = 0 ∨
      X v u * (if cX X v u = 0 then (1 : ℤ) else 0) = 1 := by
    intro u; rcases C.bin v u with a | a <;> rw [a] <;> split_ifs <;> norm_num
  have n0nn : 0 ≤ ∑ u, X v u * (if cX X v u = 0 then (1 : ℤ) else 0) :=
    sum_nonneg fun u _ => by rcases n01 u with h | h <;> omega
  have n1 : ∑ u, X v u * (if cX X v u = 0 then (1 : ℤ) else 0) = 1 := by omega
  have hsum : ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) = 1098 := by omega
  refine ⟨hsum, ?_⟩
  obtain ⟨z, hz1⟩ := exists_one (fun u => X v u * (if cX X v u = 0 then (1 : ℤ) else 0)) n01 (by rw [n1])
  have hz1' : X v z * (if cX X v z = 0 then (1 : ℤ) else 0) = 1 := hz1
  have hz : X v z = 1 := by
    rcases C.bin v z with a | a
    · rw [a] at hz1'; norm_num at hz1'
    · exact a
  have hz0 : cX X v z = 0 := by
    by_contra h; rw [ite_eq_right h] at hz1'; norm_num at hz1'
  have dz : dX X z = 11 := by
    have one := single_le_sum (fun u _ => tw u) (mem_univ z)
    have zero : ∑ u, X v u * (264 + 13 * cX X v u -
        3 * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2)) = 0 := by rw [tot, deg]; omega
    rw [zero, hz, hz0] at one
    have : 11 ≤ dX X z := by nlinarith
    have := C.hi z; omega
  refine ⟨z, hz, hz0, dz, fun u hu uz => ?_⟩
  rcases loc u hu with h | h
  · exfalso
    have := ind_ge C v (fun u => cX X v u = 0) {u, z} (by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨hu, h⟩
      · exact ⟨hz, hz0⟩)
    rw [card_insert_of_notMem (by simp [uz]), card_singleton] at this
    omega
  · exact h

theorem mI01 (C : Cell47 X) (v w t : V) : mI X v w t = 0 ∨ mI X v w t = 1 := by
  unfold mI; rcases C.bin v t with a | a <;> rcases miss01 X C.bin v t w with b | b <;> rw [a, b] <;> norm_num

theorem mI_one (C : Cell47 X) {v w t : V} (h : mI X v w t = 1) : X v t = 1 := by
  unfold mI at h; rcases C.bin v t with a | a
  · rw [a, zero_mul] at h; norm_num at h
  · exact a

theorem mI_le (C : Cell47 X) (v w t : V) : mI X v w t ≤ X v t := by
  unfold mI; rcases C.bin v t with a | a <;> rcases miss01 X C.bin v t w with b | b <;> rw [a, b] <;> norm_num

omit [DecidableEq V] in
theorem cH_self (C : Cell47 X) (v x : V) : cH X v x x = cX X v x := by
  simp only [cH, cX]; apply sum_congr rfl; intro t _; rcases C.bin x t with h | h <;> rw [h] <;> ring

theorem perW (C : Cell47 X) {v z w : V} (hv : dX X v = 11) (hz : X v z = 1)
    (zN : ∀ u, X v u = 1 → X z u = 0) (mz : mI X v w z = 0)
    (hK : ∀ u, X v u = 1 → u ≠ z → cX X v u = 3)
    (indep : ∀ p q, X p q = 1 → mI X v w p * mI X v w q = 0)
    (c1 : ∀ p q, mI X v w p = 1 → mI X v w q = 1 → p ≠ q → cH X v p q = 1) :
    ∑ t, mI X v w t ≤ 4 ∧ (∑ t, mI X v w t = 4 → ∀ t, WI X v z w t = 1 → jI X v w t = 2) := by
  have deg : ∑ u, X v u = 11 := hv
  have mzne : ∀ {x}, mI X v w x = 1 → x ≠ z := fun h e => by rw [e, mz] at h; norm_num at h

  have jz : ∀ t, X v t * jI X v w t = WI X v z w t * jI X v w t := by
    intro t
    unfold WI
    rcases C.bin v t with a | a
    · rw [a]; ring
    by_cases e : t = z
    · have : jI X v w t = 0 := by
        apply sum_eq_zero; intro x _
        rcases mI01 C v w x with h | h
        · rw [h, zero_mul]
        · rw [e, zN x (mI_one C h), mul_zero]
      rw [this]; ring
    rcases mI01 C v w t with h | h
    · rw [a, h, ite_eq_right e]; ring
    · have : jI X v w t = 0 := by
        apply sum_eq_zero; intro x _
        rcases C.bin t x with b | b
        · rw [b, mul_zero]
        · have := indep t x b; rw [h, one_mul] at this; rw [this, zero_mul]
      rw [this]; ring

  have S1 : ∑ t, X v t * jI X v w t = 3 * ∑ t, mI X v w t := by
    have e : ∀ t, X v t * jI X v w t = ∑ x, mI X v w x * (X v t * X x t) := by
      intro t; simp only [jI, mul_sum]; apply sum_congr rfl; intro x _; rw [C.symm t x]; ring
    rw [sum_congr rfl (fun t _ => e t), sum_comm, mul_sum]
    apply sum_congr rfl; intro x _
    rw [← mul_sum]
    change mI X v w x * cX X v x = _
    rcases mI01 C v w x with h | h
    · rw [h]; ring
    · rw [h, hK x (mI_one C h) (mzne h)]; ring

  have S2 : ∑ t, X v t * jI X v w t ^ 2 = (∑ t, mI X v w t) ^ 2 + 2 * ∑ t, mI X v w t := by
    have e : ∀ t, X v t * jI X v w t ^ 2 =
        ∑ x, ∑ y, mI X v w x * mI X v w y * (X v t * X x t * X y t) := by
      intro t; unfold jI; rw [sq, sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro x _; rw [mul_sum]; apply sum_congr rfl; intro y _
      rw [C.symm t x, C.symm t y]; ring
    rw [sum_congr rfl (fun t _ => e t), sum_comm]
    have e2 : ∀ x, ∑ t, ∑ y, mI X v w x * mI X v w y * (X v t * X x t * X y t) =
        ∑ y, (mI X v w x * mI X v w y + (if x = y then 2 * mI X v w x else 0)) := by
      intro x; rw [sum_comm]; apply sum_congr rfl; intro y _
      rw [← mul_sum]
      change mI X v w x * mI X v w y * cH X v x y = _
      rcases mI01 C v w x with h | h
      · rw [h]; split_ifs with e
        · ring
        · ring
      rcases mI01 C v w y with g | g
      · rw [g]; split_ifs with e
        · subst e; rw [g] at h; norm_num at h
        · ring
      rw [h, g]
      split_ifs with e
      · subst e; rw [cH_self C, hK x (mI_one C h) (mzne h)]; ring
      · rw [c1 x y h g e]; ring
    rw [sum_congr rfl (fun x _ => e2 x)]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sq, sum_mul_sum, mul_sum]

  have NW : ∑ t, WI X v z w t = 10 - ∑ t, mI X v w t := by
    have e : ∀ t, WI X v z w t = X v t - mI X v w t - (if t = z then X v t * (1 - mI X v w t) else 0) := by
      intro t; unfold WI mI; rcases C.bin v t with a | a <;> rw [a] <;> split_ifs <;> ring
    rw [sum_congr rfl (fun t _ => e t), sum_sub_distrib, sum_sub_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hz, mz, deg]; ring
  have W01 : ∀ t, WI X v z w t = 0 ∨ WI X v z w t = 1 := by
    intro t; unfold WI
    rcases C.bin v t with a | a <;> rcases mI01 C v w t with b | b <;> rw [a, b] <;> split_ifs <;> norm_num
  have Wv : ∀ t, WI X v z w t = 1 → X v t = 1 := by
    intro t h; unfold WI at h; rcases C.bin v t with a | a
    · rw [a] at h; norm_num at h
    · exact a
  have jle : ∀ t, X v t = 1 → 0 ≤ jI X v w t ∧ jI X v w t ≤ 3 := by
    intro t ht
    have cap := C.red v t ht
    have nn : ∀ x, 0 ≤ mI X v w x * X t x := fun x => by
      rcases mI01 C v w x with a | a <;> rcases C.bin t x with b | b <;> rw [a, b] <;> norm_num
    refine ⟨sum_nonneg fun x _ => nn x, ?_⟩
    have le : jI X v w t ≤ cX X v t := by
      apply sum_le_sum; intro x _
      have := mI_le C v w x
      rcases C.bin t x with b | b <;> rw [b] <;> linarith
    linarith

  have A1 : ∑ t, WI X v z w t * jI X v w t = 3 * ∑ t, mI X v w t := by
    rw [← S1]; exact sum_congr rfl fun t _ => (jz t).symm
  have A2 : ∑ t, WI X v z w t * jI X v w t ^ 2 = (∑ t, mI X v w t) ^ 2 + 2 * ∑ t, mI X v w t := by
    rw [← S2]; apply sum_congr rfl; intro t _
    have := jz t; rw [sq, ← mul_assoc, ← mul_assoc, this]
  have up : ∑ t, WI X v z w t * jI X v w t ≤ 3 * ∑ t, WI X v z w t := by
    rw [mul_sum]; apply sum_le_sum; intro t _
    rcases W01 t with h | h
    · rw [h]; norm_num
    · rw [h]; have := jle t (Wv t h); linarith
  have sq0 : 0 ≤ ∑ t, WI X v z w t * (jI X v w t - 2) ^ 2 := sum_nonneg fun t _ => by
    rcases W01 t with h | h <;> rw [h] <;> positivity
  have expand : ∑ t, WI X v z w t * (jI X v w t - 2) ^ 2 =
      ∑ t, WI X v z w t * jI X v w t ^ 2 - 4 * ∑ t, WI X v z w t * jI X v w t + 4 * ∑ t, WI X v z w t := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; apply sum_congr rfl; intro t _; ring
  rw [expand, A2, A1, NW] at sq0
  rw [A1, NW] at up
  have k5 : ∑ t, mI X v w t ≤ 5 := by linarith
  have k4 : ∑ t, mI X v w t ≤ 4 := by
    by_contra h
    have : ∑ t, mI X v w t = 5 := by omega
    rw [this] at sq0; norm_num at sq0
  refine ⟨k4, fun h4 t ht => ?_⟩
  have tot0 : ∑ t, WI X v z w t * (jI X v w t - 2) ^ 2 = 0 := by
    rw [expand, A2, A1, NW, h4]; norm_num
  have nn : ∀ t, 0 ≤ WI X v z w t * (jI X v w t - 2) ^ 2 := fun t => by
    rcases W01 t with h | h <;> rw [h] <;> positivity
  have one := single_le_sum (fun t _ => nn t) (mem_univ t)
  rw [tot0, ht, one_mul] at one
  nlinarith [sq_nonneg (jI X v w t - 2)]

end K0

section K0fin

variable {X}

theorem WI_sum (C : Cell47 X) {v z w : V} (hv : dX X v = 11) (hz : X v z = 1) (mz : mI X v w z = 0) :
    ∑ t, WI X v z w t = 10 - ∑ t, mI X v w t := by
  have deg : ∑ u, X v u = 11 := hv
  have e : ∀ t, WI X v z w t = X v t - mI X v w t - (if t = z then X v t * (1 - mI X v w t) else 0) := by
    intro t; unfold WI mI; rcases C.bin v t with a | a <;> rw [a] <;> split_ifs <;> ring
  rw [sum_congr rfl (fun t _ => e t), sum_sub_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hz, mz, deg]; ring

theorem WI01 (C : Cell47 X) (v z w t : V) : WI X v z w t = 0 ∨ WI X v z w t = 1 := by
  unfold WI
  rcases C.bin v t with a | a <;> rcases mI01 C v w t with b | b <;> rw [a, b] <;> split_ifs <;> norm_num

theorem WI_one (C : Cell47 X) {v z w t : V} (h : WI X v z w t = 1) : X v t = 1 ∧ t ≠ z := by
  unfold WI at h
  by_cases e : t = z
  · rw [ite_eq_left e, mul_zero] at h; norm_num at h
  · rcases C.bin v t with a | a
    · rw [a] at h; norm_num at h
    · exact ⟨a, e⟩

theorem k0_petersen (C : Cell47 X) {v : V} (hv : dX X v = 11) (h10 : ∀ u, X v u = 1 → 10 ≤ dX X u) :
    False := by
  have h9 : ∀ u, X v u = 1 → 9 ≤ dX X u := fun u hu => by have := h10 u hu; omega
  obtain ⟨hsum, z, hz, hz0, dz, hK⟩ := k0_root C hv h10
  have sy : ∀ {p q : V}, X p q = 1 → X q p = 1 := fun h => by rw [C.symm]; exact h
  have deg : ∑ u, X v u = 11 := hv
  have hK' : ∀ u, X v u = 1 → u ≠ z → cX X v u = 3 := fun u hu uz => (hK u hu uz).1

  have zN : ∀ u, X v u = 1 → X z u = 0 := by
    intro u hu
    have t0 : ∀ t, 0 ≤ X v t * X z t := fun t => by
      rcases C.bin v t with a | a <;> rcases C.bin z t with b | b <;> rw [a, b] <;> norm_num
    have one := single_le_sum (fun t _ => t0 t) (mem_univ u)
    have e : ∑ t, X v t * X z t = 0 := hz0
    rw [e, hu, one_mul] at one
    rcases C.bin z u with b | b
    · exact b
    · omega
  have sZ : sM X v z = 0 := by rw [sM_eq C hv hz, dz, hz0]; norm_num
  have missZ : ∀ w, miss X v z w = 0 := by
    intro w
    have m0 : ∀ t, 0 ≤ miss X v z t := fun t => by rcases miss01 X C.bin v z t with h | h <;> omega
    have one := single_le_sum (fun t _ => m0 t) (mem_univ w)
    have e : ∑ t, miss X v z t = 0 := sZ
    rw [e] at one
    have := m0 w; omega
  have zY : ∀ w, w ≠ v → X v w = 0 → X z w = 1 := by
    intro w wv w0
    have := missZ w
    simp only [miss, yv, wv, w0, ↓reduceIte] at this
    rcases C.bin z w with b | b
    · rw [b] at this; norm_num at this
    · exact b

  have kc1 : ∀ p q, X v p = 1 → p ≠ z → X v q = 1 → q ≠ z → q ≠ p → X p q = 0 → cH X v p q = 1 := by
    intro p q hp pz hq qz qp pq0
    obtain ⟨h3, d10⟩ := hK p hp pz
    have g1 : ∀ u, X v u = 1 → u ≠ p → cH X v p u ≤ 1 := fun u hu up =>
      cH_le_one C fun t t' hne ht k1 k2 ht' k1' k2' =>
        noC4 C hv h9 hp d10 h3 ht ht' hu k1 k1' (sy k2) (sy k2') hne up
    have g0 : ∀ u, X v u = 1 → X p u = 1 → cH X v p u = 0 := fun u hu hpu =>
      cH_zero C fun t ht k1 k2 => tri_free C hv h9 hp hu ht hpu k1 k2
    have sP : ∑ t, X v t * X p t * (cX X v t - 1) = 6 := by
      have e : ∀ t, X v t * X p t * (cX X v t - 1) = 2 * (X v t * X p t) := by
        intro t
        rcases C.bin v t with a | a
        · rw [a]; ring
        rcases C.bin p t with b | b
        · rw [b]; ring
        have tz : t ≠ z := fun e => by rw [e] at b; have := zN p hp; rw [C.symm] at this; omega
        rw [a, b, hK' t a tz]; ring
      rw [sum_congr rfl (fun t _ => e t), ← mul_sum]
      have : ∑ t, X v t * X p t = 3 := h3
      rw [this]; norm_num
    have fP := far_le C hv hp g1 g0
    rw [h3, sP] at fP
    have pz0 : X p z = 0 := by rw [C.symm]; exact zN p hp
    have cz : cH X v p z = 0 := cH_zero C fun t ht _ k2 => by rw [zN t ht] at k2; norm_num at k2
    have fz : fr X v p z = 1 := by simp [fr, hz, Ne.symm pz, pz0, cz]
    by_contra hc
    have c0 : cH X v p q = 0 := by have := g1 q hq qp; have := cH_nonneg C v p q; omega
    have fq : fr X v p q = 1 := by simp [fr, hq, qp, pq0, c0]
    have two := sum_le_sum_of_subset_of_nonneg (subset_univ {z, q}) (f := fr X v p)
      (fun t _ _ => fr_nonneg C v p t)
    rw [sum_pair (Ne.symm qz), fz, fq] at two
    linarith

  have xadj : ∀ p q, X v p = 1 → p ≠ z → X v q = 1 → q ≠ z → X p q = 1 → xM X v p q = 0 := by
    intro p q hp pz hq qz pq
    have pq' : p ≠ q := fun e => by rw [e, C.diag] at pq; norm_num at pq
    obtain ⟨h3p, d10p⟩ := hK p hp pz
    obtain ⟨h3q, d10q⟩ := hK q hq qz
    have c0 : cH X v p q = 0 := cH_zero C fun t ht k1 k2 => tri_free C hv h9 hp hq ht pq k1 k2
    rw [xM_val C hv hsum hp hq pq', d10p, d10q, pq, c0, sM_eq C hv hp, sM_eq C hv hq, d10p, d10q, h3p, h3q]
    norm_num

  have mIe : ∀ w, w ≠ v → X v w = 0 → ∀ t, mI X v w t = X v t - X v t * X w t := by
    intro w wv w0 t; simp only [mI, miss, yv, wv, w0, ↓reduceIte]; rw [C.symm t w]; ring
  have mzw : ∀ w, mI X v w z = 0 := fun w => by unfold mI; rw [missZ w, mul_zero]
  have mzne : ∀ {w x}, mI X v w x = 1 → x ≠ z := fun {w x} h e => by rw [e, mzw w] at h; norm_num at h
  have Yfacts : ∀ w, w ≠ v → X v w = 0 →
      ∑ t, mI X v w t ≤ 4 ∧ (∑ t, mI X v w t = 4 → ∀ t, WI X v z w t = 1 → jI X v w t = 2) := by
    intro w wv w0
    have mm : ∀ {x}, mI X v w x = 1 → miss X v x w = 1 := fun {x} h => by
      have a := mI_one C h; unfold mI at h; rw [a, one_mul] at h; exact h
    have indep : ∀ p q, X p q = 1 → mI X v w p * mI X v w q = 0 := by
      intro p q pq
      rcases mI01 C v w p with a | a
      · rw [a, zero_mul]
      rcases mI01 C v w q with b | b
      · rw [b, mul_zero]
      exfalso
      have x0 := xadj p q (mI_one C a) (mzne a) (mI_one C b) (mzne b) pq
      have nn : ∀ t, 0 ≤ miss X v p t * miss X v q t := fun t => by
        rcases miss01 X C.bin v p t with c | c <;> rcases miss01 X C.bin v q t with d | d <;> rw [c, d] <;>
          norm_num
      have one := single_le_sum (fun t _ => nn t) (mem_univ w)
      have e : ∑ t, miss X v p t * miss X v q t = 0 := x0
      rw [e, mm a, mm b] at one; norm_num at one
    have c1 : ∀ p q, mI X v w p = 1 → mI X v w q = 1 → p ≠ q → cH X v p q = 1 := by
      intro p q a b pq
      have pq0 : X p q = 0 := by
        rcases C.bin p q with c | c
        · exact c
        · have := indep p q c; rw [a, b] at this; norm_num at this
      exact kc1 p q (mI_one C a) (mzne a) (mI_one C b) (mzne b) (Ne.symm pq) pq0
    exact perW C hv hz zN (mzw w) hK' indep c1

  obtain ⟨w, hwY⟩ : ∃ w, yv X v w ≠ 0 := by
    have : ∑ w, yv X v w ≠ 0 := by rw [yv_sum C hv]; norm_num
    obtain ⟨w, _, h⟩ := exists_ne_zero_of_sum_ne_zero this
    exact ⟨w, h⟩
  have wv : w ≠ v := fun e => by simp [yv, e] at hwY
  have w0 : X v w = 0 := by
    rcases C.bin v w with a | a
    · exact a
    · simp [yv, a] at hwY

  have dsplit : ∀ w, w ≠ v → X v w = 0 → dX X w = cX X z w + cX X v w := by
    intro w wv w0
    have zu : ∀ u, X z u = (if u = v then 1 else 0) + yv X v u := by
      intro u
      by_cases e : u = v
      · subst e; simp [yv, sy hz]
      · rcases C.bin v u with a | a
        · rw [zY u e a]; simp [yv, e, a]
        · rw [zN u a]; simp [yv, e, a]
    unfold dX cX
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [zu u]
    by_cases e : u = v
    · subst e; simp [yv, C.diag]
    · rcases C.bin v u with a | a <;> simp [yv, e, a]

  have zw := zY w wv w0
  have blue := C.blue v w (Ne.symm wv) w0
  have red := C.red z w zw
  rw [dsplit w wv w0, hv] at blue
  obtain ⟨w', zw', ww'⟩ := one_page C (show 1 ≤ cX X z w by omega)
  have w'v : w' ≠ v := fun e => by rw [e, C.symm, w0] at ww'; norm_num at ww'
  have w'0 : X v w' = 0 := by
    rcases C.bin v w' with a | a
    · exact a
    · rw [zN w' a] at zw'; norm_num at zw'

  have redw := C.red w w' ww'
  have low : ∑ t, X v t * X w t * X w' t ≤ cX X w w' := by
    apply sum_le_sum; intro t _
    rcases C.bin v t with a | a <;> rcases C.bin w t with b | b <;> rcases C.bin w' t with c | c <;>
      rw [a, b, c] <;> norm_num
  have tri : ∀ t, X v t * X w t * X w' t =
      X v t - mI X v w t - mI X v w' t + mI X v w t * mI X v w' t := by
    intro t; rw [mIe w wv w0 t, mIe w' w'v w'0 t]
    rcases C.bin v t with a | a <;> rw [a] <;> ring
  rw [sum_congr rfl (fun t _ => tri t), sum_add_distrib, sum_sub_distrib, sum_sub_distrib, deg] at low
  obtain ⟨k4, j2⟩ := Yfacts w wv w0
  obtain ⟨k4', j2'⟩ := Yfacts w' w'v w'0
  have cnn : ∀ t, 0 ≤ mI X v w t * mI X v w' t := fun t => by
    rcases mI01 C v w t with a | a <;> rcases mI01 C v w' t with b | b <;> rw [a, b] <;> norm_num
  have csum := sum_nonneg (fun t (_ : t ∈ univ) => cnn t)
  have kk : ∑ t, mI X v w t = 4 := by linarith
  have kk' : ∑ t, mI X v w' t = 4 := by linarith
  have c0 : ∑ t, mI X v w t * mI X v w' t = 0 := by linarith
  have dis : ∀ t, mI X v w t * mI X v w' t = 0 := fun t => by
    have := single_le_sum (fun t _ => cnn t) (mem_univ t); rw [c0] at this; have := cnn t; omega

  have prod : ∀ t, WI X v z w t * mI X v w' t = mI X v w' t - mI X v w t * mI X v w' t := by
    intro t
    rcases mI01 C v w' t with b | b
    · rw [b]; ring
    · unfold WI; rw [mI_one C b, ite_eq_right (mzne b), b]; ring
  have cnt : ∑ t, WI X v z w t * (1 - mI X v w' t) = 2 := by
    have e : ∀ t, WI X v z w t * (1 - mI X v w' t) =
        WI X v z w t - (mI X v w' t - mI X v w t * mI X v w' t) := fun t => by rw [← prod t]; ring
    rw [sum_congr rfl (fun t _ => e t), sum_sub_distrib, sum_sub_distrib, WI_sum C hv hz (mzw w), kk, kk', c0]
    norm_num
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ t, WI X v z w t * (1 - mI X v w' t) ≠ 0 by
    rw [cnt]; norm_num)
  have hW : WI X v z w t = 1 := by
    rcases WI01 C v z w t with h | h
    · rw [h, zero_mul] at ht; exact absurd rfl ht
    · exact h
  have hm' : mI X v w' t = 0 := by
    rcases mI01 C v w' t with h | h
    · exact h
    · rw [h] at ht; norm_num at ht
  obtain ⟨tv, tz⟩ := WI_one C hW
  have hW' : WI X v z w' t = 1 := by unfold WI; rw [tv, hm', ite_eq_right tz]; norm_num
  have a2 := j2 kk t hW
  have b2 := j2' kk' t hW'

  have cap := C.red v t tv
  have sum_le : jI X v w t + jI X v w' t ≤ cX X v t := by
    unfold jI cX
    rw [← sum_add_distrib]; apply sum_le_sum; intro x _
    rcases C.bin t x with c | c
    · rw [c]; simp
    · rw [c]
      rcases mI01 C v w x with a | a
      · rw [a]; have := mI_le C v w' x; linarith
      · have d := dis x
        rw [a, one_mul] at d
        rw [a, d, mI_one C a]; norm_num
  linarith

end K0fin

theorem has_low (C : Cell47 X) {v : V} (hv : dX X v = 11) : ∃ u, X v u = 1 ∧ dX X u ≤ 8 := by
  by_contra hno
  push Not at hno
  have h9 : ∀ u, X v u = 1 → 9 ≤ dX X u := fun u hu => by have := hno u hu; omega
  by_cases hk : ∃ u, X v u = 1 ∧ dX X u = 9
  · exact k1_false C hv h9 hk
  · push Not at hk
    exact k0_petersen C hv (fun u hu => by have := h9 u hu; have := hk u hu; omega)

section NoEleven

variable {X}

def lossF (d h : ℤ) : ℤ := 101 - (8 * d + (30 - 2 * d) * h - h ^ 2)

def lossV (Y : V → V → ℤ) (v u : V) : ℤ := lossF (dX Y u) (cX Y v u)

theorem exists_third (g : V → ℤ) (h01 : ∀ w, g w = 0 ∨ g w = 1) (h3 : 3 ≤ ∑ w, g w) (x y : V) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ g z = 1 := by
  by_contra hno
  push Not at hno
  have : ∑ w, g w ≤ ∑ w, ((if w = x then 1 else 0 : ℤ) + (if w = y then 1 else 0 : ℤ)) := by
    apply sum_le_sum; intro w _
    by_cases e : w = x
    · subst e
      by_cases f : w = y
      · subst f; rcases h01 w with h | h <;> simp [h]
      · rcases h01 w with h | h <;> simp [h, f]
    · by_cases f : w = y
      · subst f; rcases h01 w with h | h <;> simp [h, e]
      · rcases h01 w with h | h
        · simp [e, f, h]
        · exact absurd h (hno w e f)
  rw [sum_add_distrib] at this
  simp at this
  omega

theorem pp_cases (C : Cell47 X) {v u x y : V} (hvu : X v u = 1) (hvx : X v x = 1) (hux : X u x = 1)
    (hvy : X v y = 1) (huy : X u y = 1) (hxy : x ≠ y) :
    cX X x v + cX X x u + cX X y v + cX X y u ≤ 12 ∧
      (16 - (22 - dX X v - dX X u + cX X v u) ≤ cX X x v + cX X x u + cX X y v + cX X y u ∨
        dX X x + dX X y ≤ cX X x v + cX X x u + cX X y v + cX X y u - 1 + (22 - dX X v - dX X u + cX X v u)) := by
  have sy : ∀ {p q : V}, X p q = 1 → X q p = 1 := fun h => by rw [C.symm]; exact h
  have r1 := C.red x v (sy hvx)
  have r2 := C.red x u (sy hux)
  have r3 := C.red y v (sy hvy)
  have r4 := C.red y u (sy huy)
  refine ⟨by linarith, ?_⟩
  have pp := page_pair C hvu hvx hux hvy huy
  rcases C.bin x y with h | h
  · have cap := C.blue x y hxy h
    rw [h] at pp; left; linarith
  · have cap := C.red x y h
    rw [h] at pp; right; linarith

theorem loc11_pages (C : Cell47 X) {v u : V} (hv : dX X v = 11) (hmin : ∀ w, 7 ≤ dX X w)
    (hu : X v u = 1) (du : dX X u = 11) (h2 : 2 ≤ cX X v u) :
    cX X v u = 3 ∧ ∀ t, X v t = 1 → X u t = 1 → dX X t = 7 := by
  have c3 := C.red v u hu
  obtain ⟨x, y, hxy, hvx, hux, hvy, huy⟩ := two_pages C h2
  have seven : ∀ p q, p ≠ q → X v p = 1 → X u p = 1 → X v q = 1 → X u q = 1 →
      dX X p = 7 ∧ dX X q = 7 := by
    intro p q hpq hvp hup hvq huq
    obtain ⟨cr, hc⟩ := pp_cases C hu hvp hup hvq huq hpq
    have := hmin p
    have := hmin q
    rw [hv, du] at hc
    omega
  obtain ⟨dx, dy⟩ := seven x y hxy hvx hux hvy huy
  refine ⟨?_, fun t hvt hut => ?_⟩
  · by_contra hne
    have e : cX X v u = 2 := by omega
    obtain ⟨cr, hc⟩ := pp_cases C hu hvx hux hvy huy hxy
    rw [hv, du, e] at hc
    omega
  · by_cases tx : t = x
    · rw [tx]; exact dx
    · exact (seven t x tx hvt hut hvx hux).1

omit [DecidableEq V] in
theorem loc11_1 (C : Cell47 X) {v u : V} (hv : dX X v = 11) (hmin : ∀ w, 7 ≤ dX X w)
    (_hu : X v u = 1) (du : dX X u = 11) (h1 : cX X v u = 1) :
    ∃ w, X v w = 1 ∧ X u w = 1 ∧ dX X w = 7 ∧ cX X v w = 3 := by
  obtain ⟨w, hvw, huw⟩ := one_page C (by omega : 1 ≤ cX X v u)
  have t := tri_ie C v u w
  have r1 := C.red v w hvw
  have r2 := C.red u w huw
  have := hmin w
  rw [hv, du, h1] at t
  exact ⟨w, hvw, huw, by omega, by omega⟩

theorem loc10_2 (C : Cell47 X) {v u : V} (hv : dX X v = 11) (hmin : ∀ w, 7 ≤ dX X w)
    (hu : X v u = 1) (du : dX X u = 10) (h2 : cX X v u = 2) :
    ∃ x y, x ≠ y ∧ X v x = 1 ∧ X v y = 1 ∧ X u x = 1 ∧ X u y = 1 ∧ dX X x = 7 ∧ dX X y = 7 := by
  obtain ⟨x, y, hxy, hvx, hux, hvy, huy⟩ := two_pages C (by omega : 2 ≤ cX X v u)
  obtain ⟨cr, hc⟩ := pp_cases C hu hvx hux hvy huy hxy
  have := hmin x
  have := hmin y
  rw [hv, du, h2] at hc
  exact ⟨x, y, hxy, hvx, hvy, hux, huy, by omega, by omega⟩

theorem tight_page7 (C : Cell47 X) {v u x : V} (hv : dX X v = 11) (hmin : ∀ w, 7 ≤ dX X w)
    (hu : X v u = 1) (du : dX X u = 10) (h3 : cX X v u = 3) (hx : X v x = 1) (hux : X u x = 1)
    (dx : 8 ≤ dX X x) : cX X v x = 3 := by
  have h01 : ∀ w, X v w * X u w = 0 ∨ X v w * X u w = 1 := fun w => by
    rcases C.bin v w with p | p <;> rcases C.bin u w with q | q <;> rw [p, q] <;> norm_num
  obtain ⟨y, hyx, hy⟩ := exists_other (fun w => X v w * X u w) h01 (by simp only [cX] at h3; linarith) x
  obtain ⟨cr, hc⟩ := pp_cases C hu hx hux (both_of C hy).1 (both_of C hy).2 (Ne.symm hyx)
  have sy : ∀ {p q : V}, X p q = 1 → X q p = 1 := fun h => by rw [C.symm]; exact h
  have r1 := C.red x v (sy hx)
  have r2 := C.red x u (sy hux)
  have r3 := C.red y v (sy (both_of C hy).1)
  have r4 := C.red y u (sy (both_of C hy).2)
  have := hmin y
  rw [hv, du, h3] at hc
  have : 3 ≤ cX X x v := by omega
  rw [cX_comm]; omega

omit [DecidableEq V] in
theorem loss_facts7 (C : Cell47 X) {v u : V} (hmin : ∀ w, 7 ≤ dX X w)
    (hloc : ∀ w, X v w = 1 → dX X w = 11 → cX X v w ≤ 1)
    (hu : X v u = 1) :
    0 ≤ lossV X v u ∧ (lossV X v u ≤ 1 → dX X u = 10 ∧ cX X v u = 3) ∧
      (cX X v u ≠ 3 → ¬(dX X u = 10 ∧ cX X v u = 2) → ¬(dX X u = 11 ∧ cX X v u = 1) →
        9 ≤ lossV X v u ∧ (lossV X v u ≤ 9 → dX X u = 9 ∧ cX X v u = 2)) ∧
      (dX X u ≤ 8 → 4 ≤ lossV X v u) ∧
      (dX X u ≤ 8 → cX X v u ≠ 3 → lossV X v u ≤ 13 → dX X u = 8 ∧ cX X v u = 2) ∧
      (dX X u = 7 → 6 ≤ lossV X v u) ∧ (dX X u = 10 → cX X v u = 2 → lossV X v u = 5) ∧
      (dX X u = 11 → cX X v u = 1 → lossV X v u = 6) := by
  have c3 := C.red v u hu
  have c0 := h_nonneg C v u
  have dmax := C.hi u
  have dmin := hmin u
  obtain hd | hd | hd | hd | hd :
      dX X u = 7 ∨ dX X u = 8 ∨ dX X u = 9 ∨ dX X u = 10 ∨ dX X u = 11 := by omega
  all_goals first
    | (rcases (show cX X v u = 0 ∨ cX X v u = 1 ∨ cX X v u = 2 ∨ cX X v u = 3 by omega) with hh | hh | hh | hh <;>
        simp only [lossV, lossF, hd, hh] <;> norm_num; done)
    | (have h1 : cX X v u ≤ 1 := hloc u hu hd
       rcases (show cX X v u = 0 ∨ cX X v u = 1 by omega) with hh | hh <;>
         simp only [lossV, lossF, hd, hh] <;> norm_num)

theorem no11_root (C : Cell47 X) (hmin : ∀ u, 7 ≤ dX X u) {v : V} (hv : dX X v = 11)
    (hloc : ∀ w, X v w = 1 → dX X w = 11 → cX X v w ≤ 1) : False := by
  have sy : ∀ {p q : V}, X p q = 1 → X q p = 1 := fun h => by rw [C.symm]; exact h
  have deg : ∑ u, X v u = 11 := hv
  have LF := fun {u : V} (hu : X v u = 1) => loss_facts7 C hmin hloc hu
  have lb := sum146 C hv
  have tot : ∑ u, X v u * lossV X v u ≤ 13 := by
    have e : ∑ u, X v u * lossV X v u = 101 * ∑ u, X v u -
        ∑ u, X v u * (8 * dX X u + (30 - 2 * dX X u) * cX X v u - cX X v u ^ 2) := by
      rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro u _; simp only [lossV, lossF]; ring
    rw [e, deg]; linarith
  have nn : ∀ u, 0 ≤ X v u * lossV X v u := fun u => by
    rcases C.bin v u with a | a
    · rw [a, zero_mul]
    · rw [a, one_mul]; exact (LF a).1
  have one_le : ∀ a, X v a = 1 → lossV X v a ≤ 13 := fun a ha => by
    have := single_le_sum (fun u _ => nn u) (mem_univ a)
    rw [ha, one_mul] at this; linarith
  have two_le : ∀ a b, a ≠ b → X v a = 1 → X v b = 1 → lossV X v a + lossV X v b ≤ 13 := by
    intro a b hab ha hb
    have := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b} : Finset V))
      (f := fun u => X v u * lossV X v u) (fun u _ _ => nn u)
    rw [sum_pair hab] at this
    simp only [ha, hb, one_mul] at this; linarith
  have three_le : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → X v a = 1 → X v b = 1 → X v c = 1 →
      lossV X v a + lossV X v b + lossV X v c ≤ 13 := by
    intro a b c hab hac hbc ha hb hc
    have := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b, c} : Finset V))
      (f := fun u => X v u * lossV X v u) (fun u _ _ => nn u)
    rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton] at this
    simp only [ha, hb, hc, one_mul] at this; linarith
  have ne_of : ∀ {a b : V}, X a b = 1 → b ≠ a := fun {a b} h e => by
    rw [e, C.diag] at h; norm_num at h

  have no102 : ∀ w, X v w = 1 → dX X w = 10 → cX X v w = 2 → False := by
    intro w hw d10 h2
    obtain ⟨x, y, xy, hvx, hvy, hwx, hwy, dx, dy⟩ := loc10_2 C hv hmin hw d10 h2
    have := three_le w x y (Ne.symm (ne_of hwx)) (Ne.symm (ne_of hwy)) xy hw hvx hvy
    have := (LF hw).2.2.2.2.2.2.1 d10 h2
    have := (LF hvx).2.2.2.2.2.1 dx
    have := (LF hvy).2.2.2.2.2.1 dy
    linarith

  have no111 : ∀ w, X v w = 1 → dX X w = 11 → cX X v w = 1 → False := by
    intro w hw d11 h1
    obtain ⟨z, hvz, hwz, dz, hz3⟩ := loc11_1 C hv hmin hw d11 h1
    have lw := (LF hw).2.2.2.2.2.2.2 d11 h1
    have lz := (LF hvz).2.2.2.2.2.1 dz
    have rest : ∀ a, X v a = 1 → a ≠ w → cX X v a = 3 := by
      intro a ha aw
      by_cases az : a = z
      · rw [az]; exact hz3
      · have := three_le w z a (Ne.symm (ne_of hwz)) (Ne.symm aw) (Ne.symm az) hw hvz ha
        exact ((LF ha).2.1 (by linarith)).2
    have pt : ∀ u, X v u * cX X v u = 3 * X v u - (if u = w then 2 else 0) := by
      intro u
      by_cases uw : u = w
      · rw [uw, hw, h1]; simp
      · rcases C.bin v u with a | a
        · rw [a]; simp [uw]
        · rw [a, rest u a uw]; simp [uw]
    have e : ∑ u, X v u * cX X v u = 31 := by
      rw [sum_congr rfl fun u _ => pt u, sum_sub_distrib, ← mul_sum, deg]; simp
    obtain ⟨r, hr⟩ := h_sum_even C v
    omega
  obtain ⟨ul, hul, dle⟩ := has_low X C hv
  have all3 : ∀ w, X v w = 1 → cX X v w = 3 := by
    intro w hw
    by_contra hne
    have L3 := (LF hw).2.2.1 hne (fun ⟨a, b⟩ => no102 w hw a b) (fun ⟨a, b⟩ => no111 w hw a b)
    have G4 := (LF hul).2.2.2.1 dle
    by_cases wu : w = ul
    · subst wu
      obtain ⟨d8, h2⟩ := (LF hw).2.2.2.2.1 dle hne (one_le w hw)
      have l13 : lossV X v w = 13 := by simp only [lossV, lossF, d8, h2]; norm_num
      obtain ⟨y, hvy, hwy⟩ := one_page C (show 1 ≤ cX X v w by omega)
      have := two_le w y (Ne.symm (ne_of hwy)) hw hvy
      obtain ⟨dy, hy3⟩ := (LF hvy).2.1 (by linarith)
      have := tight_page7 C hv hmin hvy dy hy3 hw (sy hwy) (by omega)
      omega
    · have := two_le w ul wu hw hul
      obtain ⟨d9, h2⟩ := L3.2 (by linarith)
      obtain ⟨y1, y2, y12, hv1, hw1, hv2, hw2⟩ := two_pages C (show 2 ≤ cX X v w by omega)
      have ex : ∃ y, X v y = 1 ∧ X w y = 1 ∧ y ≠ ul := by
        by_cases e : y1 = ul
        · exact ⟨y2, hv2, hw2, fun e2 => y12 (e.trans e2.symm)⟩
        · exact ⟨y1, hv1, hw1, e⟩
      obtain ⟨y, hvy, hwy, yul⟩ := ex
      have := three_le w ul y wu (Ne.symm (ne_of hwy)) (Ne.symm yul) hw hul hvy
      have := (LF hul).1
      obtain ⟨dy, hy3⟩ := (LF hvy).2.1 (by linarith)
      have := tight_page7 C hv hmin hvy dy hy3 hw (sy hwy) (by omega)
      omega
  have e33 : ∑ u, X v u * cX X v u = 33 := by
    have pt : ∀ u, X v u * cX X v u = 3 * X v u := fun u => by
      rcases C.bin v u with a | a
      · rw [a]; ring
      · rw [a, all3 u a]; ring
    rw [sum_congr rfl fun u _ => pt u, ← mul_sum, deg]; norm_num
  obtain ⟨r, hr⟩ := h_sum_even C v
  omega

def ind7 (Y : V → V → ℤ) (t : V) : ℤ := if dX Y t = 7 then 1 else 0

def ind11 (Y : V → V → ℤ) (t : V) : ℤ := if dX Y t = 11 then 1 else 0

theorem adj_all7 (C : Cell47 X) (hmin : ∀ u, 7 ≤ dX X u) (hn7 : ∑ t, ind7 X t = 3) {w u : V}
    (hw : dX X w = 11) (hu : X w u = 1) (du : dX X u = 11) (h2 : 2 ≤ cX X w u) (t : V) (ht : dX X t = 7) :
    X w t = 1 := by
  obtain ⟨e3, pg⟩ := loc11_pages C hw hmin hu du h2
  have pt : ∀ s, X w s * X u s ≤ X w s * ind7 X s := by
    intro s
    rcases C.bin w s with a | a
    · simp [a]
    · rcases C.bin u s with b | b
      · simp only [a, b, ind7]; split_ifs <;> norm_num
      · simp [a, b, ind7, pg s a b]
  have le1 : ∀ s, X w s * ind7 X s ≤ ind7 X s := by
    intro s
    rcases C.bin w s with a | a <;> simp only [a, ind7] <;> split_ifs <;> norm_num
  have s1 : ∑ s, X w s * X u s ≤ ∑ s, X w s * ind7 X s := sum_le_sum fun s _ => pt s
  have s3 : ∑ s, X w s * ind7 X s ≤ ∑ s, ind7 X s := sum_le_sum fun s _ => le1 s
  have s2 : ∑ s, (ind7 X s - X w s * ind7 X s) = 0 := by
    rw [sum_sub_distrib]; simp only [cX] at e3; linarith
  have z := (sum_eq_zero_iff_of_nonneg (fun s _ => sub_nonneg.mpr (le1 s))).mp s2 t (mem_univ t)
  simp only [ind7, ite_eq_left_of_eq_true _ _ (eq_true ht)] at z
  rcases C.bin w t with a | a
  · rw [a] at z; norm_num at z
  · exact a

omit [DecidableEq V] in

theorem red77 (C : Cell47 X) {w x y : V} (hwx : X w x = 1) (hwy : X w y = 1) (hxy : x ≠ y) (dx : dX X x = 7)
    (dy : dX X y = 7) : X x y = 1 := by
  rcases C.bin x y with h | h
  · have cap := C.blue x y hxy h
    have one : X x w * X y w ≤ cX X x y :=
      single_le_sum (f := fun s => X x s * X y s)
        (fun s _ => by rcases C.bin x s with a | a <;> rcases C.bin y s with b | b <;> rw [a, b] <;> norm_num)
        (mem_univ w)
    rw [C.symm x w, C.symm y w, hwx, hwy] at one
    rw [dx, dy] at cap
    linarith
  · exact h

theorem root_choice (C : Cell47 X) (hmin : ∀ u, 7 ≤ dX X u) (hn7 : ∑ t, ind7 X t = 3)
    (hn11 : 3 ≤ ∑ t, ind11 X t) :
    ∃ v, dX X v = 11 ∧ ∀ u, X v u = 1 → dX X u = 11 → cX X v u ≤ 1 := by
  by_contra H
  push Not at H
  have all7 : ∀ w, dX X w = 11 → ∀ t, dX X t = 7 → X w t = 1 := by
    intro w hw t ht
    obtain ⟨u, hu, du, h2⟩ := H w hw
    exact adj_all7 C hmin hn7 hw hu du (by omega) t ht
  obtain ⟨w, hw⟩ : ∃ w, dX X w = 11 := by
    by_contra hno
    push Not at hno
    have : ∑ t, ind11 X t = 0 := sum_eq_zero fun t _ => by simp [ind11, hno t]
    omega
  have h01 : ∀ t, ind7 X t = 0 ∨ ind7 X t = 1 := fun t => by unfold ind7; split_ifs <;> simp
  obtain ⟨x, -, hx⟩ := exists_other (ind7 X) h01 (by omega) w
  obtain ⟨y, hyx, hy⟩ := exists_other (ind7 X) h01 (by omega) x
  have dx : dX X x = 7 := by by_contra h; simp [ind7, h] at hx
  have dy : dX X y = 7 := by by_contra h; simp [ind7, h] at hy
  have red : ∀ a b, a ≠ b → dX X a = 7 → dX X b = 7 → X a b = 1 := fun a b hab da db =>
    red77 C (all7 w hw a da) (all7 w hw b db) hab da db
  have pt : ∀ t, ind7 X t - (if t = x then 1 else 0) - (if t = y then 1 else 0) + ind11 X t ≤ X x t * X y t := by
    intro t
    by_cases tx : t = x
    · rw [tx]; simp [ind11, dx, C.diag, hx, Ne.symm hyx]
    by_cases ty : t = y
    · rw [ty]; simp [ind11, dy, C.diag, hy, hyx]
    have nn : 0 ≤ X x t * X y t := by
      rcases C.bin x t with a | a <;> rcases C.bin y t with b | b <;> rw [a, b] <;> norm_num
    by_cases d7 : dX X t = 7
    · have a := red x t (Ne.symm tx) dx d7
      have b := red y t (Ne.symm ty) dy d7
      simp only [ind7, ind11, ite_eq_right_of_eq_false _ _ (eq_false tx), ite_eq_right_of_eq_false _ _ (eq_false ty), a, b, d7]; norm_num
    by_cases d11 : dX X t = 11
    · have a : X x t = 1 := by rw [C.symm]; exact all7 t d11 x dx
      have b : X y t = 1 := by rw [C.symm]; exact all7 t d11 y dy
      simp only [ind7, ind11, ite_eq_right_of_eq_false _ _ (eq_false d7), ite_eq_left_of_eq_true _ _ (eq_true d11), ite_eq_right_of_eq_false _ _ (eq_false tx), ite_eq_right_of_eq_false _ _ (eq_false ty), a, b]; norm_num
    · simp only [ind7, ind11, ite_eq_right_of_eq_false _ _ (eq_false d7), ite_eq_right_of_eq_false _ _ (eq_false d11), ite_eq_right_of_eq_false _ _ (eq_false tx), ite_eq_right_of_eq_false _ _ (eq_false ty)]; linarith
  have tot := sum_le_sum fun t (_ : t ∈ (univ : Finset V)) => pt t
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at tot
  have cap := C.red x y (red x y (Ne.symm hyx) dx dy)
  simp only [cX] at cap
  linarith

theorem no11_min7 (C : Cell47 X) (hmin : ∀ u, 7 ≤ dX X u)
    (hcase : (∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → dX X a = 7 → dX X b = 7 → dX X c = 7 → False) ∨
      (∑ t, ind7 X t = 3 ∧ 3 ≤ ∑ t, ind11 X t))
    {v : V} (hv : dX X v = 11) : False := by
  rcases hcase with h7 | ⟨hn7, hn11⟩
  · refine no11_root C hmin hv fun u hu du => ?_
    by_contra h
    push Not at h
    obtain ⟨e3, pg⟩ := loc11_pages C hv hmin hu du (by omega)
    obtain ⟨x, y, hxy, hvx, hux, hvy, huy⟩ := two_pages C (show 2 ≤ cX X v u by omega)
    have h01 : ∀ w, X v w * X u w = 0 ∨ X v w * X u w = 1 := fun w => by
      rcases C.bin v w with p | p <;> rcases C.bin u w with q | q <;> rw [p, q] <;> norm_num
    obtain ⟨z, zx, zy, hz⟩ := exists_third (fun w => X v w * X u w) h01 e3.ge x y
    obtain ⟨hvz, huz⟩ := both_of C hz
    exact h7 x y z hxy (Ne.symm zx) (Ne.symm zy) (pg x hvx hux) (pg y hvy huy) (pg z hvz huz)
  · obtain ⟨r, hr, hloc⟩ := root_choice C hmin hn7 hn11
    exact no11_root C hmin hr hloc

end NoEleven

section Bridge

set_option linter.concreteInstances false

variable [Cell] {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

theorem cell47_of_graph (hm : Cell.m = 4) (hn : Cell.n = 7) (hW : Fintype.card W = 22)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hhi : ∀ x, degR G x ≤ 11) : Cell47 (ar G) where
  symm x y := ar_symm G x y
  bin x y := by unfold ar; split_ifs <;> simp
  diag x := ar_self G x
  card := hW
  hi x := hhi x
  red x y h := by
    have hxy : x ≠ y := fun e => by rw [e, ar_self] at h; norm_num at h
    have t := tdef_nonneg G red blue x y
    rw [tdef_point, ab_of_ne G hxy, h] at t
    have : (CR : ℤ) = 3 := by simp [CR, hm]
    simp only [Ne.symm hxy, ↓reduceIte] at t
    show cRR G x y ≤ 3
    norm_num at t
    linarith
  blue x y hxy h := by
    have t := tdef_nonneg G red blue x y
    rw [tdef_point, ab_of_ne G hxy, h] at t
    have : (CB : ℤ) = 6 := by simp [CB, hn]
    simp only [Ne.symm hxy, ↓reduceIte, hW] at t
    show cRR G x y ≤ degR G x + degR G y - 14
    push_cast at t
    norm_num at t
    linarith

theorem no11_graph (hm : Cell.m = 4) (hn : Cell.n = 7) (hW : Fintype.card W = 22)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hlo : ∀ x, 7 ≤ degR G x) (hhi : ∀ x, degR G x ≤ 11)
    (hcase : (∀ a b c, a ≠ b → a ≠ c → b ≠ c → degR G a = 7 → degR G b = 7 → degR G c = 7 → False) ∨
      (∑ t, ind7 (ar G) t = 3 ∧ 3 ≤ ∑ t, ind11 (ar G) t))
    (v : W) (hv : degR G v = 11) : False :=
  no11_min7 (cell47_of_graph G hm hn hW red blue hhi) hlo hcase hv

end Bridge

def no11Check (vals hv : List ℕ) : Bool :=
  (List.range vals.length).all
      (fun i => decide (hv.getD i 0 = 0) || (decide (7 ≤ vals.getD i 0) && decide (vals.getD i 0 ≤ 11))) &&
    (List.range vals.length).any (fun i => decide (vals.getD i 0 = 11) && decide (1 ≤ hv.getD i 0)) &&
    (List.range vals.length).all (fun i => !decide (vals.getD i 0 = 7) || decide (hv.getD i 0 ≤ 2) ||
      (decide (hv.getD i 0 = 3) &&
        (List.range vals.length).any (fun j => decide (vals.getD j 0 = 11) && decide (3 ≤ hv.getD j 0))))

set_option linter.concreteInstances false in
theorem noHist_no11 [Cell] (hm : Cell.m = 4) (hn : Cell.n = 7) (hN : Cell.N = 22) (vals hv : List ℕ)
    (hc : no11Check vals hv = true) : NoHist vals hv := by
  intro G _ red blue hvals hcnt
  simp only [no11Check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨hsupp, ⟨i, hi, h11, hpos⟩⟩, h7c⟩ := hc
  have hW : Fintype.card (Fin Cell.N) = 22 := by simp [hN]
  have dR : ∀ x, degR G x = (G.degree x : ℤ) := degree_card G
  have idx : ∀ x, ∃ j < vals.length, vals.getD j 0 = G.degree x ∧ 1 ≤ hv.getD j 0 := by
    intro x
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp (hvals x)
    have gj : vals.getD j 0 = G.degree x := by simp [List.getD_eq_getElem?_getD, hj, hjx]
    refine ⟨j, hj, gj, ?_⟩
    rw [← hcnt j hj]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, gj.symm⟩⟩
  have lohi : ∀ x, 7 ≤ G.degree x ∧ G.degree x ≤ 11 := by
    intro x
    obtain ⟨j, hj, gj, pj⟩ := idx x
    rcases hsupp j hj with h0 | h
    · omega
    · rw [← gj]; exact h
  obtain ⟨v, hv11⟩ : ∃ v, G.degree v = 11 := by
    have := hcnt i hi
    rw [h11] at this
    have hne : (univ.filter (fun u => G.degree u = 11)).Nonempty := by
      rw [← card_pos, this]; omega
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, (mem_filter.mp hv).2⟩
  have lo : ∀ x, 7 ≤ degR G x := fun x => by rw [dR]; exact_mod_cast (lohi x).1
  have hi : ∀ x, degR G x ≤ 11 := fun x => by rw [dR]; exact_mod_cast (lohi x).2
  have hv' : degR G v = 11 := by rw [dR, hv11]; rfl
  by_cases three : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.degree a = 7 ∧ G.degree b = 7 ∧ G.degree c = 7
  · obtain ⟨a, b, c, hab, hac, hbc, ha', hb', hc'⟩ := three
    obtain ⟨j, hj, gj, _⟩ := idx a
    rw [ha'] at gj
    have cnt := hcnt j hj
    rw [gj] at cnt
    have sub : ({a, b, c} : Finset (Fin Cell.N)) ⊆ univ.filter (fun u => G.degree u = 7) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [ha', hb', hc']
    have c3 : ({a, b, c} : Finset (Fin Cell.N)).card = 3 := by
      rw [card_eq_three]; exact ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ge3 := card_le_card sub
    rw [c3, cnt] at ge3
    rcases h7c j hj with (h | h) | ⟨h3, k, hk, gk, pk⟩
    · exact absurd gj h
    · omega
    · have cnt11 := hcnt k hk
      rw [gk] at cnt11
      have s7 : ∑ t, ind7 (ar G) t = ((univ.filter fun u => G.degree u = 7).card : ℤ) := by
        rw [card_filter]; push_cast
        apply sum_congr rfl; intro t _
        unfold ind7; rw [show dX (ar G) t = degR G t from rfl, dR]
        split_ifs <;> omega
      have s11 : ∑ t, ind11 (ar G) t = ((univ.filter fun u => G.degree u = 11).card : ℤ) := by
        rw [card_filter]; push_cast
        apply sum_congr rfl; intro t _
        unfold ind11; rw [show dX (ar G) t = degR G t from rfl, dR]
        split_ifs <;> omega
      refine no11_graph G hm hn hW red blue lo hi (Or.inr ⟨?_, ?_⟩) v hv'
      · rw [s7]; exact_mod_cast cnt.trans h3
      · rw [s11]; exact_mod_cast le_of_le_of_eq pk cnt11.symm
  · refine no11_graph G hm hn hW red blue lo hi (Or.inl ?_) v hv'
    intro a b c hab hac hbc ha hb hc
    rw [dR] at ha hb hc
    exact three ⟨a, b, c, hab, hac, hbc, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc⟩

end LeapsInBounds.Proofs.BookRamsey4722
