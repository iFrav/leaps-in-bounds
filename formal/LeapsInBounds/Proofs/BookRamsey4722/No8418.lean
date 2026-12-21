module

public import LeapsInBounds.Proofs.BookRamsey4722.Basic
import Mathlib.Tactic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No8418

open Finset LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamsey4722

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def i8 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (w : Fin 22) : ℤ := if degR G w = 8 then 1 else 0

def a8 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (v : Fin 22) : ℤ := ∑ w, ar G v w * i8 G w

def out (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (x y : Fin 22) : ℤ :=
  ∑ w, (1 - i8 G w) * (ar G x w * ar G y w)

theorem ar01 (u v : Fin 22) : ar G u v = 0 ∨ ar G u v = 1 := by
  unfold ar; split_ifs <;> simp

structure Setup (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (x1 x2 x3 x4 : Fin 22) : Prop where
  valid : Valid G
  deg : ∀ v, degR G v = 8 ∨ degR G v = 9
  n12 : x1 ≠ x2
  n13 : x1 ≠ x3
  n14 : x1 ≠ x4
  n23 : x2 ≠ x3
  n24 : x2 ≠ x4
  n34 : x3 ≠ x4
  L : ∀ w, degR G w = 8 ↔ w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4

variable {x1 x2 x3 x4 : Fin 22}

theorem Setup.perm (S : Setup G x1 x2 x3 x4) {y1 y2 y3 y4 : Fin 22} (n12 : y1 ≠ y2) (n13 : y1 ≠ y3)
    (n14 : y1 ≠ y4) (n23 : y2 ≠ y3) (n24 : y2 ≠ y4) (n34 : y3 ≠ y4)
    (hy : ∀ w, (w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4) → (w = y1 ∨ w = y2 ∨ w = y3 ∨ w = y4))
    (hy' : ∀ w, (w = y1 ∨ w = y2 ∨ w = y3 ∨ w = y4) → (w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4)) :
    Setup G y1 y2 y3 y4 :=
  ⟨S.valid, S.deg, n12, n13, n14, n23, n24, n34, fun w => (S.L w).trans ⟨hy w, hy' w⟩⟩

theorem i8_eq (S : Setup G x1 x2 x3 x4) (w : Fin 22) :
    i8 G w = (if w = x1 then 1 else 0) + (if w = x2 then 1 else 0) + (if w = x3 then 1 else 0) +
      (if w = x4 then 1 else 0) := by
  have := S.n12; have := S.n13; have := S.n14; have := S.n23; have := S.n24; have := S.n34
  unfold i8
  by_cases h : degR G w = 8
  · rcases (S.L w).1 h with rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
  · have h' : ¬(w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4) := fun h' => h ((S.L w).2 h')
    simp only [not_or] at h'
    obtain ⟨m1, m2, m3, m4⟩ := h'
    simp [h, m1, m2, m3, m4]

theorem a8_eq (S : Setup G x1 x2 x3 x4) (v : Fin 22) :
    a8 G v = ar G v x1 + ar G v x2 + ar G v x3 + ar G v x4 := by
  simp [a8, i8_eq S, mul_add, sum_add_distrib]

theorem sum_i8 (S : Setup G x1 x2 x3 x4) : ∑ w, i8 G w = 4 := by
  simp [i8_eq S, sum_add_distrib]

theorem rho_eq (S : Setup G x1 x2 x3 x4) (v : Fin 22) :
    rhoAct G v = 2 * a8 G v - (if degR G v = 8 then 4 else 1) := by
  have dw : ∀ w, degR G w = 9 - i8 G w := fun w => by
    unfold i8; rcases S.deg w with h | h <;> simp [h]
  have sd : ∑ w, degR G w = 194 := by
    rw [sum_congr rfl fun w _ => dw w, sum_sub_distrib, sum_i8 S]; simp
  have sa : ∑ w, ar G v w * degR G w = 9 * degR G v - a8 G v := by
    have e : ∀ w, ar G v w * degR G w = 9 * ar G v w - ar G v w * i8 G w := fun w => by rw [dw w]; ring
    rw [sum_congr rfl fun w _ => e w, sum_sub_distrib, ← mul_sum]; rfl
  rw [rowSum_eq, sd, sa]
  rcases S.deg v with h | h <;> rw [h] <;> norm_num <;> linarith

theorem a8_lo (S : Setup G x1 x2 x3 x4) (v : Fin 22) : (if degR G v = 8 then 2 else 1) ≤ a8 G v := by
  have h := rho_eq S v
  have n := rhoAct_nonneg (G := G) S.valid.1 S.valid.2 v
  split_ifs at h ⊢ <;> omega

theorem sat (S : Setup G x1 x2 x3 x4) {v : Fin 22} (h : rhoAct G v = 0) (w : Fin 22) : tdef G v w = 0 :=
  (sum_eq_zero_iff_of_nonneg fun w _ => tdef_nonneg' S.valid v w).mp h w (mem_univ w)

theorem tdef_ne {u w : Fin 22} (hne : u ≠ w) :
    tdef G u w = 3 * ar G u w + (1 - ar G u w) * (degR G u + degR G w - 14) - cRR G u w := by
  have z : (if w = u then (1 : ℤ) else 0) = 0 := by simp [Ne.symm hne]
  rw [tdef_point, ab_of_ne G hne, CR_eq, CB_eq, z, Fintype.card_fin]
  push_cast
  ring

theorem sum_a8 (S : Setup G x1 x2 x3 x4) : ∑ v, a8 G v = 32 := by
  unfold a8
  rw [sum_comm]
  have e : ∀ w, ∑ v, ar G v w * i8 G w = 8 * i8 G w := by
    intro w
    rw [← sum_mul]
    have dc : ∑ v, ar G v w = degR G w := by
      unfold degR; exact sum_congr rfl fun v _ => ar_symm G v w
    rw [dc]; unfold i8
    rcases S.deg w with h | h <;> simp [h]
  rw [sum_congr rfl fun w _ => e w, ← mul_sum]
  linarith [sum_i8 S]

theorem sum_out (S : Setup G x1 x2 x3 x4) :
    ∑ v, (1 - i8 G v) * (a8 G v - 1) = 14 - (a8 G x1 + a8 G x2 + a8 G x3 + a8 G x4) := by
  have e : ∀ v, (1 - i8 G v) * (a8 G v - 1) = a8 G v - 1 + i8 G v - i8 G v * a8 G v := fun v => by ring
  have h2 : ∑ v, i8 G v * a8 G v = a8 G x1 + a8 G x2 + a8 G x3 + a8 G x4 := by
    simp [i8_eq S, add_mul, sum_add_distrib]
  have h1 : ∑ v : Fin 22, (1 : ℤ) = 22 := by simp
  rw [sum_congr rfl fun v _ => e v, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_a8 S, sum_i8 S, h2,
    h1]
  ring

theorem codeg_split (S : Setup G x1 x2 x3 x4) (x y : Fin 22) :
    cRR G x y = ar G x x1 * ar G y x1 + ar G x x2 * ar G y x2 + ar G x x3 * ar G y x3 +
      ar G x x4 * ar G y x4 + out G x y := by
  have e : ∀ w, ar G x w * ar G y w =
      i8 G w * (ar G x w * ar G y w) + (1 - i8 G w) * (ar G x w * ar G y w) := fun w => by ring
  rw [cRR, sum_congr rfl fun w _ => e w, sum_add_distrib, out]
  congr 1
  simp [i8_eq S, add_mul, sum_add_distrib]

theorem rho_zero (S : Setup G x1 x2 x3 x4) {x : Fin 22} (hx : degR G x = 8) (ha : a8 G x = 2) :
    rhoAct G x = 0 := by
  rw [rho_eq S, ha]; simp [hx]

theorem codeg_blue8 (S : Setup G x1 x2 x3 x4) {x y : Fin 22} (hxy : x ≠ y) (hx : degR G x = 8)
    (hy : degR G y = 8) (ha : a8 G x = 2) (h0 : ar G x y = 0) : cRR G x y = 2 := by
  have := sat S (rho_zero S hx ha) y
  rw [tdef_ne hxy, h0, hx, hy] at this; linarith

theorem codeg_red3 (S : Setup G x1 x2 x3 x4) {x y : Fin 22} (hxy : x ≠ y) (hx : degR G x = 8)
    (ha : a8 G x = 2) (h1 : ar G x y = 1) : cRR G x y = 3 := by
  have := sat S (rho_zero S hx ha) y
  rw [tdef_ne hxy, h1] at this; linarith

set_option linter.unusedSimpArgs false in

theorem no_C4 (h12 : ar G x1 x2 = 1) (h23 : ar G x2 x3 = 1) (h34 : ar G x3 x4 = 1) (h41 : ar G x4 x1 = 1)
    (h13 : ar G x1 x3 = 0) (h24 : ar G x2 x4 = 0) (S : Setup G x1 x2 x3 x4) : False := by
  have e21 : ar G x2 x1 = 1 := by rw [ar_symm]; exact h12
  have e32 : ar G x3 x2 = 1 := by rw [ar_symm]; exact h23
  have e43 : ar G x4 x3 = 1 := by rw [ar_symm]; exact h34
  have e14 : ar G x1 x4 = 1 := by rw [ar_symm]; exact h41
  have e31 : ar G x3 x1 = 0 := by rw [ar_symm]; exact h13
  have e42 : ar G x4 x2 = 0 := by rw [ar_symm]; exact h24
  have d1 : degR G x1 = 8 := (S.L x1).2 (by simp)
  have d2 : degR G x2 = 8 := (S.L x2).2 (by simp)
  have d3 : degR G x3 = 8 := (S.L x3).2 (by simp)
  have d4 : degR G x4 = 8 := (S.L x4).2 (by simp)
  have a1 : a8 G x1 = 2 := by simp [a8_eq S, ar_self, h12, h13, e14]
  have a2 : a8 G x2 = 2 := by simp [a8_eq S, ar_self, e21, h23, h24]
  have a3 : a8 G x3 = 2 := by simp [a8_eq S, ar_self, e31, e32, h34]
  have a4 : a8 G x4 = 2 := by simp [a8_eq S, ar_self, h41, e42, e43]
  have o13 : out G x1 x3 = 0 := by
    have := codeg_split S x1 x3
    rw [codeg_blue8 S S.n13 d1 d3 a1 h13] at this
    simp only [ar_self, h12, h23, h34, h41, h13, h24, e21, e32, e43, e14, e31, e42] at this
    linarith
  have o24 : out G x2 x4 = 0 := by
    have := codeg_split S x2 x4
    rw [codeg_blue8 S S.n24 d2 d4 a2 h24] at this
    simp only [ar_self, h12, h23, h34, h41, h13, h24, e21, e32, e43, e14, e31, e42] at this
    linarith
  have o12 : out G x1 x2 = 3 := by
    have := codeg_split S x1 x2
    rw [codeg_red3 S S.n12 d1 a1 h12] at this
    simp only [ar_self, h12, h23, h34, h41, h13, h24, e21, e32, e43, e14, e31, e42] at this
    linarith
  have o23 : out G x2 x3 = 3 := by
    have := codeg_split S x2 x3
    rw [codeg_red3 S S.n23 d2 a2 h23] at this
    simp only [ar_self, h12, h23, h34, h41, h13, h24, e21, e32, e43, e14, e31, e42] at this
    linarith
  have o34 : out G x3 x4 = 3 := by
    have := codeg_split S x3 x4
    rw [codeg_red3 S S.n34 d3 a3 h34] at this
    simp only [ar_self, h12, h23, h34, h41, h13, h24, e21, e32, e43, e14, e31, e42] at this
    linarith
  have o41 : out G x4 x1 = 3 := by
    have := codeg_split S x4 x1
    rw [codeg_red3 S (Ne.symm S.n14) d4 a4 h41] at this
    simp only [ar_self, h12, h23, h34, h41, h13, h24, e21, e32, e43, e14, e31, e42] at this
    linarith
  have pt : ∀ w, (1 - i8 G w) * (ar G x1 w * ar G x2 w + ar G x2 w * ar G x3 w + ar G x3 w * ar G x4 w +
      ar G x4 w * ar G x1 w) ≤ (1 - i8 G w) * (a8 G w - 1) + (1 - i8 G w) * (ar G x1 w * ar G x3 w) +
      (1 - i8 G w) * (ar G x2 w * ar G x4 w) := by
    intro w
    by_cases hw : degR G w = 8
    · simp [i8, hw]
    · have lo : 1 ≤ a8 G w := by simpa [hw] using a8_lo S w
      have i0 : i8 G w = 0 := by simp [i8, hw]
      rw [a8_eq S w, ar_symm G w x1, ar_symm G w x2, ar_symm G w x3, ar_symm G w x4] at lo
      rw [i0, a8_eq S w, ar_symm G w x1, ar_symm G w x2, ar_symm G w x3, ar_symm G w x4]
      revert lo
      rcases ar01 (G := G) x1 w with b1 | b1 <;> rcases ar01 (G := G) x2 w with b2 | b2 <;>
        rcases ar01 (G := G) x3 w with b3 | b3 <;> rcases ar01 (G := G) x4 w with b4 | b4 <;>
        norm_num [b1, b2, b3, b4]
  have tot : ∑ w, (1 - i8 G w) * (ar G x1 w * ar G x2 w + ar G x2 w * ar G x3 w + ar G x3 w * ar G x4 w +
      ar G x4 w * ar G x1 w) ≤ ∑ w, ((1 - i8 G w) * (a8 G w - 1) + (1 - i8 G w) * (ar G x1 w * ar G x3 w) +
      (1 - i8 G w) * (ar G x2 w * ar G x4 w)) := sum_le_sum fun w _ => pt w
  have eL : ∑ w, (1 - i8 G w) * (ar G x1 w * ar G x2 w + ar G x2 w * ar G x3 w + ar G x3 w * ar G x4 w +
      ar G x4 w * ar G x1 w) = out G x1 x2 + out G x2 x3 + out G x3 x4 + out G x4 x1 := by
    simp only [out, mul_add, sum_add_distrib]
  have eR : ∑ w, ((1 - i8 G w) * (a8 G w - 1) + (1 - i8 G w) * (ar G x1 w * ar G x3 w) +
      (1 - i8 G w) * (ar G x2 w * ar G x4 w)) =
      (14 - (a8 G x1 + a8 G x2 + a8 G x3 + a8 G x4)) + out G x1 x3 + out G x2 x4 := by
    rw [sum_add_distrib, sum_add_distrib, sum_out S]; rfl
  linarith

set_option linter.unusedSimpArgs false in

theorem no_diamond (h12 : ar G x1 x2 = 0) (h13 : ar G x1 x3 = 1) (h14 : ar G x1 x4 = 1)
    (h23 : ar G x2 x3 = 1) (h24 : ar G x2 x4 = 1) (h34 : ar G x3 x4 = 1) (S : Setup G x1 x2 x3 x4) :
    False := by
  have e21 : ar G x2 x1 = 0 := by rw [ar_symm]; exact h12
  have e31 : ar G x3 x1 = 1 := by rw [ar_symm]; exact h13
  have e41 : ar G x4 x1 = 1 := by rw [ar_symm]; exact h14
  have e32 : ar G x3 x2 = 1 := by rw [ar_symm]; exact h23
  have e42 : ar G x4 x2 = 1 := by rw [ar_symm]; exact h24
  have e43 : ar G x4 x3 = 1 := by rw [ar_symm]; exact h34
  have d1 : degR G x1 = 8 := (S.L x1).2 (by simp)
  have d2 : degR G x2 = 8 := (S.L x2).2 (by simp)
  have a1 : a8 G x1 = 2 := by simp [a8_eq S, ar_self, h12, h13, h14]
  have a2 : a8 G x2 = 2 := by simp [a8_eq S, ar_self, e21, h23, h24]
  have a3 : a8 G x3 = 3 := by simp [a8_eq S, ar_self, e31, e32, h34]
  have a4 : a8 G x4 = 3 := by simp [a8_eq S, ar_self, e41, e42, e43]
  have o12 : out G x1 x2 = 0 := by
    have := codeg_split S x1 x2
    rw [codeg_blue8 S S.n12 d1 d2 a1 h12] at this
    simp only [ar_self, h12, h13, h14, h23, h24, h34, e21, e31, e41, e32, e42, e43] at this
    linarith
  have o13 : out G x1 x3 = 2 := by
    have := codeg_split S x1 x3
    rw [codeg_red3 S S.n13 d1 a1 h13] at this
    simp only [ar_self, h12, h13, h14, h23, h24, h34, e21, e31, e41, e32, e42, e43] at this
    linarith
  have o14 : out G x1 x4 = 2 := by
    have := codeg_split S x1 x4
    rw [codeg_red3 S S.n14 d1 a1 h14] at this
    simp only [ar_self, h12, h13, h14, h23, h24, h34, e21, e31, e41, e32, e42, e43] at this
    linarith
  have o23 : out G x2 x3 = 2 := by
    have := codeg_split S x2 x3
    rw [codeg_red3 S S.n23 d2 a2 h23] at this
    simp only [ar_self, h12, h13, h14, h23, h24, h34, e21, e31, e41, e32, e42, e43] at this
    linarith
  have o24 : out G x2 x4 = 2 := by
    have := codeg_split S x2 x4
    rw [codeg_red3 S S.n24 d2 a2 h24] at this
    simp only [ar_self, h12, h13, h14, h23, h24, h34, e21, e31, e41, e32, e42, e43] at this
    linarith
  have pt : ∀ w, (1 - i8 G w) * (ar G x1 w * ar G x3 w + ar G x1 w * ar G x4 w + ar G x2 w * ar G x3 w +
      ar G x2 w * ar G x4 w) ≤ (1 - i8 G w) * (a8 G w - 1) + (1 - i8 G w) * (ar G x1 w * ar G x2 w) := by
    intro w
    by_cases hw : degR G w = 8
    · simp [i8, hw]
    · have lo : 1 ≤ a8 G w := by simpa [hw] using a8_lo S w
      have i0 : i8 G w = 0 := by simp [i8, hw]
      rw [a8_eq S w, ar_symm G w x1, ar_symm G w x2, ar_symm G w x3, ar_symm G w x4] at lo
      rw [i0, a8_eq S w, ar_symm G w x1, ar_symm G w x2, ar_symm G w x3, ar_symm G w x4]
      revert lo
      rcases ar01 (G := G) x1 w with b1 | b1 <;> rcases ar01 (G := G) x2 w with b2 | b2 <;>
        rcases ar01 (G := G) x3 w with b3 | b3 <;> rcases ar01 (G := G) x4 w with b4 | b4 <;>
        norm_num [b1, b2, b3, b4]
  have tot : ∑ w, (1 - i8 G w) * (ar G x1 w * ar G x3 w + ar G x1 w * ar G x4 w + ar G x2 w * ar G x3 w +
      ar G x2 w * ar G x4 w) ≤ ∑ w, ((1 - i8 G w) * (a8 G w - 1) + (1 - i8 G w) * (ar G x1 w * ar G x2 w)) :=
    sum_le_sum fun w _ => pt w
  have eL : ∑ w, (1 - i8 G w) * (ar G x1 w * ar G x3 w + ar G x1 w * ar G x4 w + ar G x2 w * ar G x3 w +
      ar G x2 w * ar G x4 w) = out G x1 x3 + out G x1 x4 + out G x2 x3 + out G x2 x4 := by
    simp only [out, mul_add, sum_add_distrib]
  have eR : ∑ w, ((1 - i8 G w) * (a8 G w - 1) + (1 - i8 G w) * (ar G x1 w * ar G x2 w)) =
      (14 - (a8 G x1 + a8 G x2 + a8 G x3 + a8 G x4)) + out G x1 x2 := by
    rw [sum_add_distrib, sum_out S]; rfl
  linarith

theorem no_K4 (h12 : ar G x1 x2 = 1) (h13 : ar G x1 x3 = 1) (h14 : ar G x1 x4 = 1)
    (h23 : ar G x2 x3 = 1) (h24 : ar G x2 x4 = 1) (h34 : ar G x3 x4 = 1) (S : Setup G x1 x2 x3 x4) :
    False := by
  have e21 : ar G x2 x1 = 1 := by rw [ar_symm]; exact h12
  have e31 : ar G x3 x1 = 1 := by rw [ar_symm]; exact h13
  have e41 : ar G x4 x1 = 1 := by rw [ar_symm]; exact h14
  have e32 : ar G x3 x2 = 1 := by rw [ar_symm]; exact h23
  have e42 : ar G x4 x2 = 1 := by rw [ar_symm]; exact h24
  have e43 : ar G x4 x3 = 1 := by rw [ar_symm]; exact h34
  have d1 : degR G x1 = 8 := (S.L x1).2 (by simp)
  have d2 : degR G x2 = 8 := (S.L x2).2 (by simp)
  have d3 : degR G x3 = 8 := (S.L x3).2 (by simp)
  have d4 : degR G x4 = 8 := (S.L x4).2 (by simp)
  have a1 : a8 G x1 = 3 := by simp [a8_eq S, ar_self, h12, h13, h14]
  have a2 : a8 G x2 = 3 := by simp [a8_eq S, ar_self, e21, h23, h24]
  have a3 : a8 G x3 = 3 := by simp [a8_eq S, ar_self, e31, e32, h34]
  have a4 : a8 G x4 = 3 := by simp [a8_eq S, ar_self, e41, e42, e43]
  have up : ∀ v, degR G v = 9 → a8 G v ≤ 1 := by
    intro v hv
    have hne : ∀ x, degR G x = 8 → v ≠ x := fun x hx e => by rw [e, hx] at hv; norm_num at hv
    have cap : ∀ x, degR G x = 8 → cRR G v x ≤ 3 := fun x hx => by
      have t := tdef_nonneg' S.valid v x
      rw [tdef_ne (hne x hx), hv, hx] at t
      rcases ar01 (G := G) v x with a | a <;> rw [a] at t <;> linarith
    have hsum : cRR G v x1 + cRR G v x2 + cRR G v x3 + cRR G v x4 = ∑ w, ar G v w * a8 G w := by
      simp only [cRR, ← sum_add_distrib]
      apply sum_congr rfl; intro w _
      rw [a8_eq S w, ar_symm G w x1, ar_symm G w x2, ar_symm G w x3, ar_symm G w x4]; ring
    have lo : ∀ w, ar G v w * (1 + 2 * i8 G w) ≤ ar G v w * a8 G w := by
      intro w
      by_cases hw : degR G w = 8
      · have i1 : i8 G w = 1 := by simp [i8, hw]
        have a3' : a8 G w = 3 := by
          rcases (S.L w).1 hw with rfl | rfl | rfl | rfl <;> assumption
        rw [i1, a3']; norm_num
      · have i0 : i8 G w = 0 := by simp [i8, hw]
        have l1 : 1 ≤ a8 G w := by simpa [hw] using a8_lo S w
        rw [i0]
        rcases ar01 (G := G) v w with a | a <;> rw [a] <;> linarith
    have sl : ∑ w, ar G v w * (1 + 2 * i8 G w) = degR G v + 2 * a8 G v := by
      simp only [mul_add, mul_one, sum_add_distrib, a8, degR, mul_sum]
      congr 1; apply sum_congr rfl; intro w _; ring
    have tot : ∑ w, ar G v w * (1 + 2 * i8 G w) ≤ ∑ w, ar G v w * a8 G w := sum_le_sum fun w _ => lo w
    have := cap x1 d1
    have := cap x2 d2
    have := cap x3 d3
    have := cap x4 d4
    rw [hv] at sl
    linarith
  have pt : ∀ v, (1 - i8 G v) * (a8 G v - 1) ≤ 0 := by
    intro v
    rcases S.deg v with hv | hv
    · simp [i8, hv]
    · have := up v hv
      have i0 : i8 G v = 0 := by simp [i8, hv]
      rw [i0]; linarith
  have tot : ∑ v, (1 - i8 G v) * (a8 G v - 1) ≤ 0 := sum_nonpos fun v _ => pt v
  rw [sum_out S, a1, a2, a3, a4] at tot
  norm_num at tot

set_option linter.unusedTactic false in

theorem no8418 (hG : Valid G) (hdeg : ∀ v, G.degree v = 8 ∨ G.degree v = 9)
    (h8 : #(univ.filter fun v => G.degree v = 8) = 4) : False := by
  have dR : ∀ v, degR G v = (G.degree v : ℤ) := degree_card G
  have deg' : ∀ v, degR G v = 8 ∨ degR G v = 9 := fun v => by
    rw [dR]; rcases hdeg v with h | h <;> simp [h]
  obtain ⟨p, t, hpt, hins, ht⟩ := card_eq_succ.mp h8
  obtain ⟨q, r, s, hqr, hqs, hrs, rfl⟩ := card_eq_three.mp ht
  simp only [mem_insert, mem_singleton, not_or] at hpt
  obtain ⟨hpq, hpr, hps⟩ := hpt
  have hL : ∀ w, degR G w = 8 ↔ w = p ∨ w = q ∨ w = r ∨ w = s := by
    intro w
    have e : w ∈ insert p ({q, r, s} : Finset (Fin 22)) ↔ G.degree w = 8 := by rw [hins]; simp
    simp only [mem_insert, mem_singleton] at e
    rw [dR]
    constructor
    · intro h; exact e.2 (by exact_mod_cast h)
    · intro h; have := e.1 h; exact_mod_cast this
  have S : Setup G p q r s := ⟨hG, deg', hpq, hpr, hps, hqr, hqs, hrs, hL⟩
  have b2 : ∀ v, degR G v = 8 → 2 ≤ a8 G v := fun v hv => by simpa [hv] using a8_lo S v
  have lp := b2 p ((hL p).2 (by simp))
  have lq := b2 q ((hL q).2 (by simp))
  have lr := b2 r ((hL r).2 (by simp))
  have ls := b2 s ((hL s).2 (by simp))
  rw [a8_eq S, ar_self] at lp
  rw [a8_eq S, ar_self, ar_symm G q p] at lq
  rw [a8_eq S, ar_self, ar_symm G r p, ar_symm G r q] at lr
  rw [a8_eq S, ar_self, ar_symm G s p, ar_symm G s q, ar_symm G s r] at ls
  rcases ar01 (G := G) p q with h1 | h1 <;> rcases ar01 (G := G) p r with h2 | h2 <;>
    rcases ar01 (G := G) p s with h3 | h3 <;> rcases ar01 (G := G) q r with h4 | h4 <;>
    rcases ar01 (G := G) q s with h5 | h5 <;> rcases ar01 (G := G) r s with h6 | h6 <;>
    first
    | omega
    | exact no_K4 h1 h2 h3 h4 h5 h6 S
    | (refine no_diamond (x1 := p) (x2 := q) (x3 := r) (x4 := s) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_diamond (x1 := p) (x2 := r) (x3 := q) (x4 := s) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_diamond (x1 := p) (x2 := s) (x3 := q) (x4 := r) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_diamond (x1 := q) (x2 := r) (x3 := p) (x4 := s) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_diamond (x1 := q) (x2 := s) (x3 := p) (x4 := r) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_diamond (x1 := r) (x2 := s) (x3 := p) (x4 := q) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_C4 (x1 := p) (x2 := q) (x3 := r) (x4 := s) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_C4 (x1 := p) (x2 := r) (x3 := q) (x4 := s) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))
    | (refine no_C4 (x1 := p) (x2 := q) (x3 := s) (x4 := r) ?_ ?_ ?_ ?_ ?_ ?_
          (S.perm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        first | assumption | exact Ne.symm ‹_› | (rwa [ar_symm]) | (intro w h; rcases h with h | h | h | h <;> simp [h]))

theorem noHist : NoHist [8, 9] [4, 18] := by
  intro G _ red blue hvals hcnt
  refine no8418 (G := G) ⟨red, blue⟩ (fun v => ?_) ?_
  · have := hvals v; simpa using this
  · have := hcnt 0 (by simp)
    simp only [List.getD_cons_zero] at this
    convert this

end LeapsInBounds.Proofs.BookRamsey4722.No8418
