module

public import LeapsInBounds.Proofs.BookRamseyGen.Basic
import Mathlib.Tactic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722
open Finset LeapsInBounds.Proofs.BookRamseyGen

variable [Cell]
set_option linter.concreteInstances false

section Comm
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cmM (u v : V) : ℤ := ar G u v + (if u = v then degR G u else 0)

def cmB (W : Type*) [Fintype W] : ℤ := (Fintype.card W : ℤ) - 2 - CB

def cmq (u : V) : ℤ := degR G u ^ 2 - ((CR : ℤ) + cmB V + 1) * degR G u

def cmQ (u : V) : ℤ := degR G u ^ 2 + ((CR : ℤ) + Fintype.card V - 1 - 3 * cmB V) * degR G u

omit [Cell] in
theorem cm_symm (u v : V) : cmM G u v = cmM G v u := by
  unfold cmM
  rw [ar_symm G u v]
  by_cases h : u = v
  · subst h; rfl
  · simp [h, Ne.symm h]

omit [Cell] in
theorem cm_row (u : V) : ∑ w, cmM G u w = 2 * degR G u := by
  simp only [cmM, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [show ∑ w, ar G u w = degR G u from rfl]
  ring

omit [Cell] in
theorem cm_col (v : V) : ∑ w, cmM G w v = 2 * degR G v := by
  rw [← cm_row G v]
  exact sum_congr rfl fun w _ => cm_symm G w v

omit [Cell] in
theorem cm_Md (u : V) : ∑ w, cmM G u w * degR G w = ∑ w, ar G u w * degR G w + degR G u ^ 2 := by
  simp only [cmM, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

omit [Cell] in
theorem cm_dM (v : V) : ∑ w, degR G w * cmM G w v = ∑ w, cmM G v w * degR G w :=
  sum_congr rfl fun w _ => by rw [cm_symm G w v, mul_comm]

omit [Cell] in

theorem cm_ab_sum (u : V) (F : V → ℤ) : ∑ v, ab G u v * F v = ∑ v, F v - F u - ∑ v, ar G u v * F v := by
  have e : ∀ v, ab G u v * F v = F v - (if v = u then F v else 0) - ar G u v * F v := by
    intro v; simp only [ab]; split_ifs <;> ring
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

theorem cm_rowid (u : V) : rhoAct G u = (CR : ℤ) * degR G u +
    ((Fintype.card V : ℤ) - 1 - degR G u) * (degR G u - cmB V) + ∑ w, degR G w -
      2 * ∑ w, ar G u w * degR G w := by
  have h1 : ∑ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
      ((Fintype.card V : ℤ) - 1 - degR G u) * (degR G u + CB + 2 - Fintype.card V) + ∑ w, degR G w -
        degR G u - ∑ w, ar G u w * degR G w := by
    have e := cm_ab_sum G u (fun v => degR G u + degR G v + CB + 2 - Fintype.card V)
    beta_reduce at e
    rw [e]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add, mul_sub,
      ← sum_mul]
    rw [show ∑ w, ar G u w = degR G u from rfl]
    ring
  have h2 : ∑ w, ar G u w * (degR G w - 1) = ∑ w, ar G u w * degR G w - degR G u := by
    simp only [mul_sub, mul_one, sum_sub_distrib]; rfl
  rw [rhoAct_formula, h1, h2]
  simp only [cmB]
  ring

omit [Cell] in

theorem cm_prod (u v : V) : ∑ w, cmM G u w * cmM G w v =
    cRR G u v + (degR G u + degR G v) * ar G u v + (if u = v then degR G u ^ 2 else 0) := by
  have e : ∀ w, cmM G u w * cmM G w v = ar G u w * ar G v w + (if w = v then ar G u w * degR G v else 0) +
      (if u = w then degR G u * ar G u v else 0) +
      (if u = w then (if u = v then degR G u ^ 2 else 0) else 0) := by
    intro w
    unfold cmM
    by_cases h1 : u = w <;> by_cases h2 : w = v
    · subst h1; subst h2; simp [ar_self, sq]
    · subst h1; simp [ar_self, h2]
    · subst h2; simp [ar_self, h1]
    · simp [h1, h2, ar_symm G w v]
  rw [sum_congr rfl fun w _ => e w]
  simp only [sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, cRR]
  ring

theorem cm_sq (u v : V) : ∑ w, cmM G u w * cmM G w v - ((CR : ℤ) + cmB V) * cmM G u v =
    degR G u + degR G v - cmB V - tdef G u v +
      (if u = v then degR G u ^ 2 - ((CR : ℤ) + cmB V + 1) * degR G u + cmB V else 0) := by
  rw [cm_prod, tdef_point]
  by_cases h : u = v
  · subst h
    simp only [cmM, ar_self, ab_self, cRR_self, ↓reduceIte]
    ring
  · simp only [cmM, h, Ne.symm h, ab_of_ne G h, ↓reduceIte, cmB]
    ring

theorem cm_comm (u v : V) :
    2 * (∑ w, cmM G u w * tdef G w v - ∑ w, tdef G u w * cmM G w v) =
      (cmQ G u - rhoAct G u) - (cmQ G v - rhoAct G v) + 2 * ar G u v * (cmq G v - cmq G u) := by
  set c : ℤ := (CR : ℤ) + cmB V with hc
  set e : V → ℤ := fun x => degR G x ^ 2 - (c + 1) * degR G x + cmB V with he
  have sq' : ∀ a b, ∑ w, cmM G a w * cmM G w b = c * cmM G a b + degR G a + degR G b - cmB V - tdef G a b +
      (if a = b then e a else 0) := fun a b => by
    have := cm_sq G a b; rw [← hc] at this; simp only [he]; linarith
  have assoc : ∑ w, cmM G u w * (∑ x, cmM G w x * cmM G x v) =
      ∑ w, (∑ x, cmM G u x * cmM G x w) * cmM G w v := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _; ring
  have hL : ∑ w, cmM G u w * (∑ x, cmM G w x * cmM G x v) = c * ∑ w, cmM G u w * cmM G w v +
      ∑ w, cmM G u w * degR G w + (degR G v - cmB V) * (2 * degR G u) - ∑ w, cmM G u w * tdef G w v +
      cmM G u v * e v := by
    have pt : ∀ w, cmM G u w * (∑ x, cmM G w x * cmM G x v) = c * (cmM G u w * cmM G w v) +
        cmM G u w * degR G w + (degR G v - cmB V) * cmM G u w - cmM G u w * tdef G w v +
        (if w = v then cmM G u v * e v else 0) := by
      intro w; rw [sq']; split_ifs with h
      · subst h; ring
      · ring
    rw [sum_congr rfl fun w _ => pt w, ← cm_row G u]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
  have hR : ∑ w, (∑ x, cmM G u x * cmM G x w) * cmM G w v = c * ∑ w, cmM G u w * cmM G w v +
      (degR G u - cmB V) * (2 * degR G v) + ∑ w, cmM G v w * degR G w - ∑ w, tdef G u w * cmM G w v +
      e u * cmM G u v := by
    have pt : ∀ w, (∑ x, cmM G u x * cmM G x w) * cmM G w v = c * (cmM G u w * cmM G w v) +
        (degR G u - cmB V) * cmM G w v + degR G w * cmM G w v - tdef G u w * cmM G w v +
        (if u = w then e u * cmM G u v else 0) := by
      intro w; rw [sq']; split_ifs with h
      · subst h; ring
      · ring
    rw [sum_congr rfl fun w _ => pt w, ← cm_col G v, ← cm_dM G v]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]
  have hMe : cmM G u v * (e v - e u) = ar G u v * (cmq G v - cmq G u) := by
    by_cases h : u = v
    · subst h; ring
    · simp only [cmM, h, ↓reduceIte, add_zero, he, cmq, hc]; ring
  have key : ∑ w, cmM G u w * tdef G w v - ∑ w, tdef G u w * cmM G w v =
      ∑ w, cmM G u w * degR G w - ∑ w, cmM G v w * degR G w - 2 * cmB V * (degR G u - degR G v) +
        ar G u v * (cmq G v - cmq G u) := by
    have eq := hL.symm.trans (assoc.trans hR)
    linear_combination -eq + hMe
  have mu := cm_Md G u
  have mv := cm_Md G v
  have ru := cm_rowid G u
  have rv := cm_rowid G v
  simp only [cmQ]
  linear_combination 2 * key + 2 * mu - 2 * mv + ru - rv

theorem cm_MD_A (u v : V) :
    ∑ w, cmM G u w * tdef G w v - ∑ w, tdef G u w * cmM G w v =
      ∑ w, ar G u w * tdef G w v - ∑ w, tdef G u w * ar G w v + (degR G u - degR G v) * tdef G u v := by
  simp only [cmM, add_mul, mul_add, sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, ↓reduceIte]
  ring

theorem cm_comm_47 (hm : Cell.m = 4) (hn : Cell.n = 7) (hV : Fintype.card V = 22) (u v : V) :
    2 * (∑ w, cmM G u w * tdef G w v - ∑ w, tdef G u w * cmM G w v) =
      (1 - 2 * ar G u v) * ((degR G u - 9) ^ 2 - (degR G v - 9) ^ 2) + rhoAct G v - rhoAct G u := by
  have h := cm_comm G u v
  have hCR : (CR : ℤ) = 3 := by simp [CR, hm]
  have hB : cmB V = 14 := by simp [cmB, CB, hn, hV]
  simp only [cmQ, cmq, hCR, hB, hV] at h
  push_cast at h
  linear_combination h

end Comm

end LeapsInBounds.Proofs.BookRamsey4722
