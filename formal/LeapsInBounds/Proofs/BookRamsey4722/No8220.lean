module

public import LeapsInBounds.Proofs.BookRamsey4722.Basic
public import LeapsInBounds.Proofs.BookRamsey4722.Commutator
import Mathlib.Tactic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No8220

open Finset LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamsey4722

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj] {u v p1 p2 p3 : Fin 22}

theorem bit (a b : Fin 22) : ar G a b = 0 ∨ ar G a b = 1 := by
  unfold ar; split_ifs <;> simp

theorem tdef_self (x : Fin 22) : tdef G x x = 0 := by simp [tdef, ar_self, ab_self]

theorem tdef_ne {a b : Fin 22} (hne : a ≠ b) :
    tdef G a b = 3 * ar G a b + (1 - ar G a b) * (degR G a + degR G b - 14) - cRR G a b := by
  have z : (if b = a then (1 : ℤ) else 0) = 0 := by simp [Ne.symm hne]
  rw [tdef_point, ab_of_ne G hne, CR_eq, CB_eq, z, Fintype.card_fin]
  push_cast
  ring

structure Setup (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u v : Fin 22) : Prop where
  valid : Valid G
  uv : u ≠ v
  du : degR G u = 8
  dv : degR G v = 8
  d9 : ∀ x, x ≠ u → x ≠ v → degR G x = 9

theorem deg_eq (S : Setup G u v) (x : Fin 22) :
    degR G x = 9 - (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  by_cases hu : x = u
  · subst hu; simp [S.du, S.uv]
  · by_cases hv : x = v
    · subst hv; simp [S.dv, hu]
    · simp [S.d9 x hu hv, hu, hv]

theorem sum_deg (S : Setup G u v) : ∑ x, degR G x = 196 := by
  rw [sum_congr rfl fun x _ => deg_eq S x]
  simp [sum_sub_distrib]

theorem sum_ad (S : Setup G u v) (x : Fin 22) :
    ∑ w, ar G x w * degR G w = 9 * degR G x - ar G x u - ar G x v := by
  have e : ∀ w, ar G x w * degR G w =
      9 * ar G x w - (if w = u then ar G x w else 0) - (if w = v then ar G x w else 0) := fun w => by
    rw [deg_eq S w]; split_ifs <;> ring
  rw [sum_congr rfl fun w _ => e w, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', sum_ite_eq']
  simp [degR]

theorem rho_u (S : Setup G u v) : rhoAct G u = 2 * ar G u v - 2 := by
  rw [rowSum_eq, sum_deg S, sum_ad S, S.du, ar_self]; ring

theorem rho_v (S : Setup G u v) : rhoAct G v = 2 * ar G v u - 2 := by
  rw [rowSum_eq, sum_deg S, sum_ad S, S.dv, ar_self]; ring

theorem rho_9 (S : Setup G u v) {x : Fin 22} (hxu : x ≠ u) (hxv : x ≠ v) :
    rhoAct G x = 1 + 2 * (ar G u x + ar G v x) := by
  rw [rowSum_eq, sum_deg S, sum_ad S, S.d9 x hxu hxv, ar_symm G x u, ar_symm G x v]; ring

theorem huv (S : Setup G u v) : ar G u v = 1 := by
  have h := rho_u S
  have n := rhoAct_nonneg (G := G) S.valid.1 S.valid.2 u
  rcases bit (G := G) u v with a | a
  · rw [a] at h; linarith
  · exact a

theorem su (S : Setup G u v) : rhoAct G u = 0 := by rw [rho_u S, huv S]; norm_num

theorem sv (S : Setup G u v) : rhoAct G v = 0 := by
  rw [rho_v S, ar_symm, huv S]; norm_num

theorem zr (S : Setup G u v) {x : Fin 22} (hx : x = u ∨ x = v) (y : Fin 22) : tdef G x y = 0 := by
  rcases hx with rfl | rfl
  · exact (sum_eq_zero_iff_of_nonneg fun w _ => tdef_nonneg' S.valid _ w).mp (su S) y (mem_univ y)
  · exact (sum_eq_zero_iff_of_nonneg fun w _ => tdef_nonneg' S.valid _ w).mp (sv S) y (mem_univ y)

theorem zc (S : Setup G u v) {x : Fin 22} (hx : x = u ∨ x = v) (y : Fin 22) : tdef G y x = 0 := by
  rw [tdef_symm]; exact zr S hx y

theorem comm9 (S : Setup G u v) {x y : Fin 22} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∑ w, ar G x w * tdef G w y - ∑ w, tdef G x w * ar G w y =
      ar G u y + ar G v y - ar G u x - ar G v x := by
  have h := cm_comm_47 G m_eq n_eq (by simp) x y
  rw [cm_MD_A G x y, S.d9 x hxu hxv, S.d9 y hyu hyv, rho_9 S hxu hxv, rho_9 S hyu hyv] at h
  linarith

theorem tight_u (S : Setup G u v) {x : Fin 22} (hxu : x ≠ u) (hxv : x ≠ v) :
    ∑ y, ar G u y * tdef G y x = 1 + ar G v x := by
  have h := cm_comm_47 G m_eq n_eq (by simp) u x
  have z1 : ∑ w, tdef G u w * ar G w x = 0 :=
    sum_eq_zero fun w _ => by rw [zr S (Or.inl rfl) w, zero_mul]
  rw [cm_MD_A G u x, z1, zr S (Or.inl rfl) x, S.du, S.d9 x hxu hxv, su S, rho_9 S hxu hxv] at h
  linarith

theorem tight_v (S : Setup G u v) {x : Fin 22} (hxu : x ≠ u) (hxv : x ≠ v) :
    ∑ y, ar G v y * tdef G y x = 1 + ar G u x := by
  have h := cm_comm_47 G m_eq n_eq (by simp) v x
  have z1 : ∑ w, tdef G v w * ar G w x = 0 :=
    sum_eq_zero fun w _ => by rw [zr S (Or.inr rfl) w, zero_mul]
  rw [cm_MD_A G v x, z1, zr S (Or.inr rfl) x, S.dv, S.d9 x hxu hxv, sv S, rho_9 S hxu hxv] at h
  linarith

theorem codeg_zero (S : Setup G u v) {x y : Fin 22} (hx : x = u ∨ x = v) (hxy : x ≠ y) (h1 : ar G x y = 1) :
    cRR G x y = 3 := by
  have := zr S hx y
  rw [tdef_ne hxy, h1] at this; linarith

def pg (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u v x : Fin 22) : ℤ := ar G u x * ar G v x

def eps (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u v x : Fin 22) : ℤ :=
  ar G u x + ar G v x - 2 * pg G u v x - (if x = u then 1 else 0) - (if x = v then 1 else 0)

def zet (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u v x : Fin 22) : ℤ :=
  (1 - ar G u x) * (1 - ar G v x)

theorem part (x : Fin 22) : (if x = u then (1 : ℤ) else 0) + (if x = v then 1 else 0) + pg G u v x +
    eps G u v x + zet G u v x = 1 := by
  unfold eps zet pg; ring

theorem uv_split (x : Fin 22) : ar G u x + ar G v x = 2 * pg G u v x + eps G u v x +
    (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  unfold eps; ring

theorem cls (S : Setup G u v) (x : Fin 22) :
    (x = u ∧ pg G u v x = 0 ∧ eps G u v x = 0 ∧ zet G u v x = 0) ∨
    (x = v ∧ pg G u v x = 0 ∧ eps G u v x = 0 ∧ zet G u v x = 0) ∨
    (x ≠ u ∧ x ≠ v ∧ pg G u v x = 1 ∧ eps G u v x = 0 ∧ zet G u v x = 0) ∨
    (x ≠ u ∧ x ≠ v ∧ pg G u v x = 0 ∧ eps G u v x = 1 ∧ zet G u v x = 0) ∨
    (x ≠ u ∧ x ≠ v ∧ pg G u v x = 0 ∧ eps G u v x = 0 ∧ zet G u v x = 1) := by
  have h1 := huv S
  have h2 : ar G v u = 1 := by rw [ar_symm]; exact h1
  by_cases hu : x = u
  · subst hu; left; simp [pg, eps, zet, ar_self, h2, S.uv]
  · by_cases hv : x = v
    · subst hv; right; left; simp [pg, eps, zet, ar_self, h1, hu]
    · rcases bit (G := G) u x with a | a <;> rcases bit (G := G) v x with b | b <;>
        simp [pg, eps, zet, a, b, hu, hv]

theorem eps_nonneg (S : Setup G u v) (x : Fin 22) : 0 ≤ eps G u v x := by
  rcases cls S x with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, -, h, -⟩ <;>
    simp [h]

theorem pg_eps (S : Setup G u v) (x : Fin 22) : pg G u v x * eps G u v x = 0 := by
  rcases cls S x with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, h, -, -⟩ | ⟨-, -, h, -, -⟩ <;>
    rw [h] <;> ring

structure Pages (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u v p1 p2 p3 : Fin 22) : Prop where
  S : Setup G u v
  n12 : p1 ≠ p2
  n13 : p1 ≠ p3
  n23 : p2 ≠ p3
  hpg : ∀ x, pg G u v x = (if x = p1 then 1 else 0) + (if x = p2 then 1 else 0) + (if x = p3 then 1 else 0)

theorem pages_exist (S : Setup G u v) : ∃ p1 p2 p3, Pages G u v p1 p2 p3 := by
  have c3 : cRR G u v = 3 := codeg_zero S (Or.inl rfl) S.uv (huv S)
  have hc : ((univ.filter fun x => G.Adj u x ∧ G.Adj v x).card : ℤ) = 3 := by
    rw [card_filter]; push_cast; rw [← c3]; unfold cRR
    apply sum_congr rfl; intro x _; unfold ar; split_ifs <;> simp_all
  obtain ⟨p1, p2, p3, h12, h13, h23, hP⟩ := card_eq_three.mp (by exact_mod_cast hc)
  refine ⟨p1, p2, p3, S, h12, h13, h23, fun x => ?_⟩
  have m := Finset.ext_iff.mp hP x
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at m
  unfold pg ar
  by_cases h : G.Adj u x ∧ G.Adj v x
  · rcases m.1 h with rfl | rfl | rfl <;>
      simp [h.1, h.2, h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  · have h' : ¬(x = p1 ∨ x = p2 ∨ x = p3) := fun h' => h (m.2 h')
    simp only [not_or] at h'
    obtain ⟨m1, m2, m3⟩ := h'
    simp only [not_and] at h
    by_cases a : G.Adj u x
    · simp [a, h a, m1, m2, m3]
    · simp [a, m1, m2, m3]

theorem page_adj (T : Pages G u v p1 p2 p3) {p : Fin 22} (hp : p = p1 ∨ p = p2 ∨ p = p3) :
    ar G u p = 1 ∧ ar G v p = 1 ∧ p ≠ u ∧ p ≠ v := by
  have one : pg G u v p = 1 := by
    rw [T.hpg p]
    have := T.n12; have := T.n13; have := T.n23
    rcases hp with rfl | rfl | rfl <;> simp_all [eq_comm]
  unfold pg at one
  have au : ar G u p = 1 := by
    rcases bit (G := G) u p with a | a <;> rcases bit (G := G) v p with b | b <;> rw [a, b] at one <;>
      first | exact a | norm_num at one
  have av : ar G v p = 1 := by rw [au, one_mul] at one; exact one
  refine ⟨au, av, fun e => ?_, fun e => ?_⟩
  · rw [e, ar_self] at au; norm_num at au
  · rw [e, ar_self] at av; norm_num at av

theorem sum_eps (T : Pages G u v p1 p2 p3) : ∑ x, eps G u v x = 8 := by
  have c3 : cRR G u v = 3 := codeg_zero T.S (Or.inl rfl) T.S.uv (huv T.S)
  unfold eps
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', sum_ite_eq']
  rw [show ∑ x, ar G u x = 8 from T.S.du, show ∑ x, ar G v x = 8 from T.S.dv,
    show ∑ x, pg G u v x = 3 from c3]
  simp

theorem sum_zet (T : Pages G u v p1 p2 p3) : ∑ y, zet G u v y = 9 := by
  have e : ∀ y, zet G u v y = 1 - ar G u y - ar G v y + ar G u y * ar G v y := fun y => by unfold zet; ring
  have c3 : cRR G u v = 3 := codeg_zero T.S (Or.inl rfl) T.S.uv (huv T.S)
  rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  rw [show ∑ y, ar G u y = 8 from T.S.du, show ∑ y, ar G v y = 8 from T.S.dv,
    show ∑ y, ar G u y * ar G v y = 3 from c3]
  simp

theorem zfacts (T : Pages G u v p1 p2 p3) {z : Fin 22} (hz : zet G u v z = 1) :
    ar G u z = 0 ∧ ar G v z = 0 ∧ z ≠ u ∧ z ≠ v := by
  have az : ar G u z = 0 ∧ ar G v z = 0 := by
    unfold zet at hz
    rcases bit (G := G) u z with a | a <;> rcases bit (G := G) v z with b | b <;> rw [a, b] at hz <;>
      norm_num at hz
    exact ⟨a, b⟩
  refine ⟨az.1, az.2, ?_, ?_⟩
  · rintro rfl
    have h2 : ar G v z = 1 := by rw [ar_symm]; exact huv T.S
    rw [az.2] at h2; norm_num at h2
  · rintro rfl
    have h1 := huv T.S
    rw [az.1] at h1; norm_num at h1

theorem zrow (T : Pages G u v p1 p2 p3) {z : Fin 22} (hz : zet G u v z = 1) :
    (∀ y, tdef G z y = tdef G z y * pg G u v y) ∧ tdef G z p1 + tdef G z p2 + tdef G z p3 = 1 := by
  obtain ⟨au, av, hzu, hzv⟩ := zfacts T hz
  have rs : ∑ y, tdef G z y = 1 := by
    have := rho_9 T.S hzu hzv
    rw [au, av] at this
    rw [show ∑ y, tdef G z y = rhoAct G z from rfl, this]; norm_num
  have tu : ∑ y, tdef G z y * ar G u y = 1 := by
    have := tight_u T.S hzu hzv
    rw [av] at this
    rw [show ∑ y, tdef G z y * ar G u y = ∑ y, ar G u y * tdef G y z from
      sum_congr rfl fun y _ => by rw [tdef_symm]; ring, this]; norm_num
  have tv : ∑ y, tdef G z y * ar G v y = 1 := by
    have := tight_v T.S hzu hzv
    rw [au] at this
    rw [show ∑ y, tdef G z y * ar G v y = ∑ y, ar G v y * tdef G y z from
      sum_congr rfl fun y _ => by rw [tdef_symm]; ring, this]; norm_num
  have nn : ∀ (a : Fin 22) y, 0 ≤ tdef G z y * (1 - ar G a y) := fun a y =>
    mul_nonneg (tdef_nonneg' T.S.valid z y) (by rcases bit (G := G) a y with b | b <;> rw [b] <;> norm_num)
  have nu : ∀ y, tdef G z y * (1 - ar G u y) = 0 := by
    have hs : ∑ y, tdef G z y * (1 - ar G u y) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib]; rw [rs, tu]; norm_num
    exact fun y => (sum_eq_zero_iff_of_nonneg fun y _ => nn u y).mp hs y (mem_univ y)
  have nv : ∀ y, tdef G z y * (1 - ar G v y) = 0 := by
    have hs : ∑ y, tdef G z y * (1 - ar G v y) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib]; rw [rs, tv]; norm_num
    exact fun y => (sum_eq_zero_iff_of_nonneg fun y _ => nn v y).mp hs y (mem_univ y)
  have sup : ∀ y, tdef G z y = tdef G z y * pg G u v y := fun y => by
    unfold pg; linear_combination nu y + ar G u y * nv y
  refine ⟨sup, ?_⟩
  have : ∑ y, tdef G z y * pg G u v y = tdef G z p1 + tdef G z p2 + tdef G z p3 := by
    simp [T.hpg, mul_add, sum_add_distrib]
  rw [← this, ← rs]
  exact (sum_congr rfl fun y _ => sup y).symm

theorem page_row (T : Pages G u v p1 p2 p3) {p : Fin 22} (hp : p = p1 ∨ p = p2 ∨ p = p3) :
    (tdef G p p1 + tdef G p p2 + tdef G p p3) + ∑ y, tdef G p y * eps G u v y +
        ∑ y, tdef G p y * zet G u v y = 5 ∧
      2 * (tdef G p p1 + tdef G p p2 + tdef G p p3) + ∑ y, tdef G p y * eps G u v y = 4 := by
  obtain ⟨hu, hv, hpu, hpv⟩ := page_adj T hp
  have rs : ∑ y, tdef G p y = 5 := by
    have := rho_9 T.S hpu hpv
    rw [hu, hv] at this
    rw [show ∑ y, tdef G p y = rhoAct G p from rfl, this]; norm_num
  have mP : ∑ y, tdef G p y * pg G u v y = tdef G p p1 + tdef G p p2 + tdef G p p3 := by
    simp [T.hpg, mul_add, sum_add_distrib]
  have pt : ∀ y, tdef G p y = tdef G p y * pg G u v y + tdef G p y * eps G u v y +
      tdef G p y * zet G u v y := by
    intro y
    have h := part (G := G) (u := u) (v := v) y
    by_cases yu : y = u
    · rw [yu, zc T.S (Or.inl rfl) p]; ring
    · by_cases yv : y = v
      · rw [yv, zc T.S (Or.inr rfl) p]; ring
      · simp only [yu, yv, ↓reduceIte] at h
        linear_combination (-tdef G p y) * h
  rw [sum_congr rfl fun y _ => pt y, sum_add_distrib, sum_add_distrib, mP] at rs
  have tu : ∑ y, tdef G p y * ar G u y = 2 := by
    have := tight_u T.S hpu hpv
    rw [hv] at this
    rw [show ∑ y, tdef G p y * ar G u y = ∑ y, ar G u y * tdef G y p from
      sum_congr rfl fun y _ => by rw [tdef_symm]; ring, this]; norm_num
  have tv : ∑ y, tdef G p y * ar G v y = 2 := by
    have := tight_v T.S hpu hpv
    rw [hu] at this
    rw [show ∑ y, tdef G p y * ar G v y = ∑ y, ar G v y * tdef G y p from
      sum_congr rfl fun y _ => by rw [tdef_symm]; ring, this]; norm_num
  have pt2 : ∀ y, tdef G p y * ar G u y + tdef G p y * ar G v y =
      2 * (tdef G p y * pg G u v y) + tdef G p y * eps G u v y := by
    intro y
    have h := uv_split (G := G) (u := u) (v := v) y
    by_cases yu : y = u
    · rw [yu, zc T.S (Or.inl rfl) p]; ring
    · by_cases yv : y = v
      · rw [yv, zc T.S (Or.inr rfl) p]; ring
      · simp only [yu, yv, ↓reduceIte, add_zero] at h
        linear_combination (tdef G p y) * h
  have s2 : ∑ y, (tdef G p y * ar G u y + tdef G p y * ar G v y) =
      ∑ y, (2 * (tdef G p y * pg G u v y) + tdef G p y * eps G u v y) := sum_congr rfl fun y _ => pt2 y
  rw [sum_add_distrib, sum_add_distrib, tu, tv, ← mul_sum, mP] at s2
  exact ⟨rs, by linarith⟩

theorem E_nonneg (T : Pages G u v p1 p2 p3) (p : Fin 22) : 0 ≤ ∑ y, tdef G p y * eps G u v y :=
  sum_nonneg fun y _ => mul_nonneg (tdef_nonneg' T.S.valid p y) (eps_nonneg T.S y)

theorem page_sat (T : Pages G u v p1 p2 p3) :
    tdef G p1 p2 = 1 ∧ tdef G p1 p3 = 1 ∧ tdef G p2 p3 = 1 ∧
      ∑ y, tdef G p1 y * eps G u v y = 0 ∧ ∑ y, tdef G p2 y * eps G u v y = 0 ∧
      ∑ y, tdef G p3 y * eps G u v y = 0 ∧
      ∑ y, tdef G p1 y * zet G u v y = 3 ∧ ∑ y, tdef G p2 y * zet G u v y = 3 ∧
      ∑ y, tdef G p3 y * zet G u v y = 3 := by
  have r1 := page_row T (Or.inl rfl)
  have r2 := page_row T (Or.inr (Or.inl rfl))
  have r3 := page_row T (Or.inr (Or.inr rfl))
  have e1 := E_nonneg T p1
  have e2 := E_nonneg T p2
  have e3 := E_nonneg T p3
  rw [tdef_self] at r1 r2 r3
  rw [tdef_symm G p2 p1] at r2
  rw [tdef_symm G p3 p1, tdef_symm G p3 p2] at r3
  have tot : ∑ y, tdef G p1 y * zet G u v y + ∑ y, tdef G p2 y * zet G u v y +
      ∑ y, tdef G p3 y * zet G u v y = 9 := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_zet T]
    apply sum_congr rfl; intro y _
    rcases cls T.S y with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
    · have := (zrow T h).2
      rw [h, tdef_symm G p1 y, tdef_symm G p2 y, tdef_symm G p3 y]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem erow (T : Pages G u v p1 p2 p3) (x : Fin 22) : ∑ y, tdef G x y * eps G u v y = 3 * eps G u v x := by
  have PS := page_sat T
  rcases cls T.S x with ⟨hx, -, h0, -⟩ | ⟨hx, -, h0, -⟩ | ⟨xu, xv, h1, h0, -⟩ | ⟨xu, xv, p0, h1, z0⟩ |
      ⟨xu, xv, -, h0, h1⟩
  · rw [h0, sum_eq_zero fun y _ => by rw [zr T.S (Or.inl hx) y, zero_mul]]; ring
  · rw [h0, sum_eq_zero fun y _ => by rw [zr T.S (Or.inr hx) y, zero_mul]]; ring
  · rw [h0, mul_zero]
    have hp : x = p1 ∨ x = p2 ∨ x = p3 := by
      rw [T.hpg x] at h1
      by_contra hn
      simp only [not_or] at hn
      obtain ⟨m1, m2, m3⟩ := hn
      simp [m1, m2, m3] at h1
    rcases hp with rfl | rfl | rfl
    · exact PS.2.2.2.1
    · exact PS.2.2.2.2.1
    · exact PS.2.2.2.2.2.1
  ·
    rw [h1]
    have hs : rhoAct G x = 3 := by
      have := uv_split (G := G) (u := u) (v := v) x
      simp only [xu, xv, ↓reduceIte, p0, h1] at this
      rw [rho_9 T.S xu xv]; linarith
    have pd : ∀ q, (q = p1 ∨ q = p2 ∨ q = p3) → tdef G x q = 0 := by
      intro q hq
      have le : tdef G q x * eps G u v x ≤ ∑ y, tdef G q y * eps G u v y :=
        single_le_sum (f := fun y => tdef G q y * eps G u v y)
          (fun y _ => mul_nonneg (tdef_nonneg' T.S.valid q y) (eps_nonneg T.S y)) (mem_univ x)
      have z : ∑ y, tdef G q y * eps G u v y = 0 := by
        rcases hq with rfl | rfl | rfl
        · exact PS.2.2.2.1
        · exact PS.2.2.2.2.1
        · exact PS.2.2.2.2.2.1
      rw [h1, mul_one, z] at le
      rw [tdef_symm]; linarith [tdef_nonneg' T.S.valid q x]
    have pt : ∀ y, tdef G x y = tdef G x y * pg G u v y + tdef G x y * eps G u v y +
        tdef G x y * zet G u v y := by
      intro y
      have h := part (G := G) (u := u) (v := v) y
      by_cases yu : y = u
      · rw [yu, zc T.S (Or.inl rfl) x]; ring
      · by_cases yv : y = v
        · rw [yv, zc T.S (Or.inr rfl) x]; ring
        · simp only [yu, yv, ↓reduceIte] at h
          linear_combination (-tdef G x y) * h
    have mP : ∑ y, tdef G x y * pg G u v y = 0 := by
      simp only [T.hpg, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
        ↓reduceIte]
      rw [pd p1 (Or.inl rfl), pd p2 (Or.inr (Or.inl rfl)), pd p3 (Or.inr (Or.inr rfl))]; ring
    have mZ : ∑ y, tdef G x y * zet G u v y = 0 := by
      apply sum_eq_zero; intro y _
      rcases cls T.S y with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩
      · rw [h, mul_zero]
      · rw [h, mul_zero]
      · rw [h, mul_zero]
      · rw [h, mul_zero]
      · rw [tdef_symm, (zrow T h).1 x, p0]; ring
    have rs : ∑ y, tdef G x y = 3 := by rw [show ∑ y, tdef G x y = rhoAct G x from rfl, hs]
    rw [sum_congr rfl fun y _ => pt y, sum_add_distrib, sum_add_distrib, mP, mZ] at rs
    linarith
  ·
    rw [h0, mul_zero]
    apply sum_eq_zero; intro y _
    rw [(zrow T h1).1 y, mul_assoc, pg_eps T.S y, mul_zero]

theorem nE (T : Pages G u v p1 p2 p3) {p : Fin 22} (hp : p = p1 ∨ p = p2 ∨ p = p3) :
    ∑ w, ar G p w * eps G u v w = 4 - 2 * (ar G p p1 + ar G p p2 + ar G p p3) := by
  obtain ⟨hu, hv, hpu, hpv⟩ := page_adj T hp
  have e : ∀ w, ar G p w * eps G u v w = ar G u w * ar G p w + ar G v w * ar G p w -
      2 * (ar G p w * pg G u v w) - (if w = u then ar G p w else 0) - (if w = v then ar G p w else 0) :=
    fun w => by unfold eps; split_ifs <;> ring
  have c1 : ∑ w, ar G u w * ar G p w = 3 := codeg_zero T.S (Or.inl rfl) (Ne.symm hpu) hu
  have c2 : ∑ w, ar G v w * ar G p w = 3 := codeg_zero T.S (Or.inr rfl) (Ne.symm hpv) hv
  have c3 : ∑ w, ar G p w * pg G u v w = ar G p p1 + ar G p p2 + ar G p p3 := by
    simp [T.hpg, mul_add, sum_add_distrib]
  rw [sum_congr rfl fun w _ => e w, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq', ← mul_sum, c1, c2, c3]
  simp only [mem_univ, ↓reduceIte]
  rw [ar_symm G p u, ar_symm G p v, hu, hv]; ring

theorem zcomm (T : Pages G u v p1 p2 p3) {z : Fin 22} (hz : zet G u v z = 1) :
    3 * ∑ x, ar G z x * eps G u v x = 8 +
      tdef G z p1 * (4 - 2 * (ar G p1 p1 + ar G p1 p2 + ar G p1 p3)) +
      tdef G z p2 * (4 - 2 * (ar G p2 p1 + ar G p2 p2 + ar G p2 p3)) +
      tdef G z p3 * (4 - 2 * (ar G p3 p1 + ar G p3 p2 + ar G p3 p3)) := by
  obtain ⟨au, av, hzu, hzv⟩ := zfacts T hz
  have sw : ∑ w, eps G u v w * (∑ x, ar G z x * tdef G x w - ∑ x, tdef G z x * ar G x w) = 8 := by
    rw [← sum_eps T]
    apply sum_congr rfl; intro w _
    rcases cls T.S w with ⟨-, -, h0, -⟩ | ⟨-, -, h0, -⟩ | ⟨-, -, -, h0, -⟩ | ⟨wu, wv, p0, h1, -⟩ |
        ⟨-, -, -, h0, -⟩
    · rw [h0]; ring
    · rw [h0]; ring
    · rw [h0]; ring
    · rw [h1, comm9 T.S hzu hzv wu wv, au, av]
      have := uv_split (G := G) (u := u) (v := v) w
      simp only [wu, wv, ↓reduceIte, p0, h1] at this
      linarith
    · rw [h0]; ring
  have split : ∑ w, eps G u v w * (∑ x, ar G z x * tdef G x w - ∑ x, tdef G z x * ar G x w) =
      ∑ w, eps G u v w * ∑ x, ar G z x * tdef G x w - ∑ w, eps G u v w * ∑ x, tdef G z x * ar G x w := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro w _; ring
  have q1 : ∑ w, eps G u v w * ∑ x, ar G z x * tdef G x w = 3 * ∑ x, ar G z x * eps G u v x := by
    have : ∑ w, eps G u v w * ∑ x, ar G z x * tdef G x w = ∑ x, ar G z x * ∑ w, tdef G x w * eps G u v w := by
      simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _; ring
    rw [this, mul_sum]; apply sum_congr rfl; intro x _; rw [erow T x]; ring
  have q2 : ∑ w, eps G u v w * ∑ x, tdef G z x * ar G x w =
      ∑ x, (tdef G z x * ∑ w, ar G x w * eps G u v w) * pg G u v x := by
    have : ∑ w, eps G u v w * ∑ x, tdef G z x * ar G x w = ∑ x, tdef G z x * ∑ w, ar G x w * eps G u v w := by
      simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _; ring
    rw [this]; apply sum_congr rfl; intro x _
    conv_lhs => rw [(zrow T hz).1 x]
    ring
  have q3 : ∑ x, (tdef G z x * ∑ w, ar G x w * eps G u v w) * pg G u v x =
      tdef G z p1 * ∑ w, ar G p1 w * eps G u v w + tdef G z p2 * ∑ w, ar G p2 w * eps G u v w +
        tdef G z p3 * ∑ w, ar G p3 w * eps G u v w := by
    simp only [T.hpg, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [split, q1, q2, q3, nE T (Or.inl rfl), nE T (Or.inr (Or.inl rfl)), nE T (Or.inr (Or.inr rfl))] at sw
  linarith

theorem z_e (T : Pages G u v p1 p2 p3) {z : Fin 22} (hz : zet G u v z = 1) :
    (tdef G z p1 = 1 → ar G p1 p2 + ar G p1 p3 = 0) ∧ (tdef G z p2 = 1 → ar G p2 p1 + ar G p2 p3 = 0) ∧
      (tdef G z p3 = 1 → ar G p3 p1 + ar G p3 p2 = 0) := by
  have h := zcomm T hz
  have s := (zrow T hz).2
  have n1 := tdef_nonneg' T.S.valid z p1
  have n2 := tdef_nonneg' T.S.valid z p2
  have n3 := tdef_nonneg' T.S.valid z p3
  rw [ar_self, ar_self, ar_self] at h
  rcases bit (G := G) p1 p2 with a12 | a12 <;> rcases bit (G := G) p1 p3 with a13 | a13 <;>
    rcases bit (G := G) p2 p1 with a21 | a21 <;> rcases bit (G := G) p2 p3 with a23 | a23 <;>
    rcases bit (G := G) p3 p1 with a31 | a31 <;> rcases bit (G := G) p3 p2 with a32 | a32 <;>
    rw [a12, a13, a21, a23, a31, a32] at h ⊢ <;>
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> omega

theorem has_z (T : Pages G u v p1 p2 p3) {p : Fin 22} (hp : p = p1 ∨ p = p2 ∨ p = p3)
    (hZ : ∑ y, tdef G p y * zet G u v y = 3) : ∃ z, zet G u v z = 1 ∧ tdef G z p = 1 := by
  by_contra hno
  push Not at hno
  have : ∑ y, tdef G p y * zet G u v y = 0 := by
    apply sum_eq_zero; intro y _
    rcases cls T.S y with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩
    · rw [h, mul_zero]
    · rw [h, mul_zero]
    · rw [h, mul_zero]
    · rw [h, mul_zero]
    · have s := (zrow T h).2
      have n1 := tdef_nonneg' T.S.valid y p1
      have n2 := tdef_nonneg' T.S.valid y p2
      have n3 := tdef_nonneg' T.S.valid y p3
      have ne := hno y h
      have le : tdef G y p ≤ 1 := by rcases hp with rfl | rfl | rfl <;> linarith
      have z0 : tdef G y p = 0 := by
        have := tdef_nonneg' T.S.valid y p
        omega
      rw [tdef_symm, z0, zero_mul]
  rw [hZ] at this; norm_num at this

theorem no8220 (hG : Valid G) (huv' : u ≠ v) (du : G.degree u = 8) (dv : G.degree v = 8)
    (d9 : ∀ x, x ≠ u → x ≠ v → G.degree x = 9) : False := by
  have dR : ∀ x, degR G x = (G.degree x : ℤ) := degree_card G
  have S : Setup G u v := ⟨hG, huv', by rw [dR, du]; rfl, by rw [dR, dv]; rfl,
    fun x hu hv => by rw [dR, d9 x hu hv]; rfl⟩
  obtain ⟨p1, p2, p3, T⟩ := pages_exist S
  obtain ⟨D12, D13, D23, -, -, -, Z1, Z2, Z3⟩ := page_sat T
  obtain ⟨z1, hz1, t1⟩ := has_z T (Or.inl rfl) Z1
  obtain ⟨z2, hz2, t2⟩ := has_z T (Or.inr (Or.inl rfl)) Z2
  obtain ⟨z3, hz3, t3⟩ := has_z T (Or.inr (Or.inr rfl)) Z3
  have e1 := (z_e T hz1).1 t1
  have e2 := (z_e T hz2).2.1 t2
  have e3 := (z_e T hz3).2.2 t3
  have nb : ∀ a b : Fin 22, 0 ≤ ar G a b := fun a b => by rcases bit (G := G) a b with h | h <;> simp [h]
  have A12 : ar G p1 p2 = 0 := by linarith [nb p1 p2, nb p1 p3]
  have A13 : ar G p1 p3 = 0 := by linarith [nb p1 p2, nb p1 p3]
  have A23 : ar G p2 p3 = 0 := by linarith [nb p2 p1, nb p2 p3]
  have A21 : ar G p2 p1 = 0 := by rw [ar_symm]; exact A12
  have A31 : ar G p3 p1 = 0 := by rw [ar_symm]; exact A13
  have A32 : ar G p3 p2 = 0 := by rw [ar_symm]; exact A23
  obtain ⟨u1, v1, p1u, p1v⟩ := page_adj T (Or.inl rfl)
  obtain ⟨u2, v2, p2u, p2v⟩ := page_adj T (Or.inr (Or.inl rfl))
  obtain ⟨u3, v3, p3u, p3v⟩ := page_adj T (Or.inr (Or.inr rfl))
  have cp : ∀ a b, a ≠ b → degR G a = 9 → degR G b = 9 → ar G a b = 0 → tdef G a b = 1 → cRR G a b = 3 :=
    fun a b hab da db h0 h1 => by rw [tdef_ne hab, h0, da, db] at h1; linarith
  have c12 := cp p1 p2 T.n12 (S.d9 p1 p1u p1v) (S.d9 p2 p2u p2v) A12 D12
  have c13 := cp p1 p3 T.n13 (S.d9 p1 p1u p1v) (S.d9 p3 p3u p3v) A13 D13
  have c23 := cp p2 p3 T.n23 (S.d9 p2 p2u p2v) (S.d9 p3 p3u p3v) A23 D23
  have n1 := nE T (Or.inl rfl)
  have n2 := nE T (Or.inr (Or.inl rfl))
  have n3 := nE T (Or.inr (Or.inr rfl))
  rw [ar_self, A12, A13] at n1
  rw [ar_self, A21, A23] at n2
  rw [ar_self, A31, A32] at n3
  have a1u : ar G p1 u = 1 := by rw [ar_symm]; exact u1
  have a2u : ar G p2 u = 1 := by rw [ar_symm]; exact u2
  have a3u : ar G p3 u = 1 := by rw [ar_symm]; exact u3
  have a1v : ar G p1 v = 1 := by rw [ar_symm]; exact v1
  have a2v : ar G p2 v = 1 := by rw [ar_symm]; exact v2
  have a3v : ar G p3 v = 1 := by rw [ar_symm]; exact v3
  have pt : ∀ x, eps G u v x * (ar G p1 x + ar G p2 x + ar G p3 x - 1) + 3 * (if x = u then 1 else 0) +
      3 * (if x = v then 1 else 0) ≤
      ar G p1 x * ar G p2 x + ar G p1 x * ar G p3 x + ar G p2 x * ar G p3 x := by
    intro x
    rcases cls S x with ⟨hx, -, h0, -⟩ | ⟨hx, -, h0, -⟩ | ⟨xu, xv, -, h, -⟩ | ⟨xu, xv, -, h, -⟩ |
        ⟨xu, xv, -, h, -⟩
    · rw [hx] at h0 ⊢; simp [h0, a1u, a2u, a3u, S.uv]
    · rw [hx] at h0 ⊢; simp [h0, a1v, a2v, a3v, Ne.symm S.uv]
    all_goals
      rcases bit (G := G) p1 x with b1 | b1 <;> rcases bit (G := G) p2 x with b2 | b2 <;>
        rcases bit (G := G) p3 x with b3 | b3 <;> simp only [h, xu, xv, ↓reduceIte, b1, b2, b3] <;> norm_num
  have tot : ∑ x, (eps G u v x * (ar G p1 x + ar G p2 x + ar G p3 x - 1) + 3 * (if x = u then 1 else 0) +
      3 * (if x = v then 1 else 0)) ≤
      ∑ x, (ar G p1 x * ar G p2 x + ar G p1 x * ar G p3 x + ar G p2 x * ar G p3 x) :=
    sum_le_sum fun x _ => pt x
  have eR : ∑ x, (ar G p1 x * ar G p2 x + ar G p1 x * ar G p3 x + ar G p2 x * ar G p3 x) =
      cRR G p1 p2 + cRR G p1 p3 + cRR G p2 p3 := by
    simp only [cRR, sum_add_distrib]
  have eL : ∑ x, (eps G u v x * (ar G p1 x + ar G p2 x + ar G p3 x - 1) + 3 * (if x = u then 1 else 0) +
      3 * (if x = v then 1 else 0)) = ∑ x, ar G p1 x * eps G u v x + ∑ x, ar G p2 x * eps G u v x +
      ∑ x, ar G p3 x * eps G u v x - ∑ x, eps G u v x + 6 := by
    have e : ∀ x, eps G u v x * (ar G p1 x + ar G p2 x + ar G p3 x - 1) + 3 * (if x = u then (1 : ℤ) else 0) +
        3 * (if x = v then 1 else 0) = ar G p1 x * eps G u v x + ar G p2 x * eps G u v x +
        ar G p3 x * eps G u v x - eps G u v x + 3 * (if x = u then 1 else 0) +
        3 * (if x = v then 1 else 0) := fun x => by ring
    rw [sum_congr rfl fun x _ => e x]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  rw [eR, eL, c12, c13, c23, n1, n2, n3, sum_eps T] at tot
  norm_num at tot

theorem noHist : NoHist [8, 9] [2, 20] := by
  intro G _ red blue hvals hcnt
  have h8 := hcnt 0 (by simp)
  simp only [List.getD_cons_zero] at h8
  obtain ⟨u, v, huv, hP⟩ := card_eq_two.mp h8
  have mem : ∀ x, G.degree x = 8 ↔ x = u ∨ x = v := fun x => by
    have := Finset.ext_iff.mp hP x
    simpa using this
  refine no8220 (G := G) (u := u) (v := v) ⟨red, blue⟩ huv ((mem u).2 (Or.inl rfl)) ((mem v).2 (Or.inr rfl))
    fun x hu hv => ?_
  have := hvals x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h
  · exact absurd ((mem x).1 h) (by simp [hu, hv])
  · exact h

end LeapsInBounds.Proofs.BookRamsey4722.No8220
