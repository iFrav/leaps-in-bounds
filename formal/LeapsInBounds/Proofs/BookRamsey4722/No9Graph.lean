module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Wit
public import LeapsInBounds.Proofs.BookRamsey4722.No9Pen
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

namespace No9

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def Sset (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) : Finset (Fin 22) :=
  univ.filter fun w => G.Adj u w

def Tset (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) : Finset (Fin 22) :=
  univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w

theorem card_Sset (u : Fin 22) : (Sset G u).card = G.degree u := by
  have h1 := degR_card G u
  have h2 := degree_card G u
  rw [h1] at h2
  exact_mod_cast h2

theorem ab_eq (u x : Fin 22) : ab G u x = if x ≠ u ∧ ¬ G.Adj u x then 1 else 0 := by
  by_cases hx : x = u
  · subst hx; simp [ab, ar]
  · by_cases a : G.Adj u x <;> simp [ab, ar, hx, a]

theorem card_Tset (u : Fin 22) : ((Tset G u).card : ℤ) = 21 - degR G u := by
  rw [← No7.sum_ab (G := G) u, Tset, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_congr rfl fun x _ => by rw [ab_eq]; split_ifs <;> simp

theorem cardAr {n : ℕ} (x : Fin 22) (f : Fin n → Fin 22) :
    ((univ.filter fun j => G.Adj x (f j)).card : ℤ) = ∑ j, ar G x (f j) := by
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by unfold ar; split_ifs <;> simp

theorem cardAr2 {n : ℕ} (x y : Fin 22) (f : Fin n → Fin 22) :
    (((univ.filter fun j => G.Adj x (f j)) ∩ univ.filter fun j => G.Adj y (f j)).card : ℤ) =
      ∑ j, ar G x (f j) * ar G y (f j) := by
  rw [← filter_and, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by
    unfold ar; by_cases a : G.Adj x (f j) <;> by_cases b : G.Adj y (f j) <;> simp [a, b]

theorem card_S9 {u : Fin 22} (hu : G.degree u = 9) : (Sset G u).card = 9 := (card_Sset u).trans hu

theorem card_T12 {u : Fin 22} (hu : G.degree u = 9) : (Tset G u).card = 12 := by
  have h := card_Tset (G := G) u
  rw [degree_card G u, hu] at h
  omega

def sv9 {u : Fin 22} (hu : G.degree u = 9) : Fin 9 ↪o Fin 22 := (Sset G u).orderEmbOfFin (card_S9 hu)

def tv9 {u : Fin 22} (hu : G.degree u = 9) : Fin 12 ↪o Fin 22 := (Tset G u).orderEmbOfFin (card_T12 hu)

theorem sum_S9 {u : Fin 22} (hu : G.degree u = 9) (f : Fin 22 → ℤ) :
    ∑ t, ar G u t * f t = ∑ i : Fin 9, f (sv9 hu i) := by
  have e : ∀ t, ar G u t * f t = if G.Adj u t then f t else 0 := fun t => by
    simp only [ar]; split_ifs <;> simp
  rw [sum_congr rfl fun t _ => e t, ← sum_filter]
  show ∑ t ∈ Sset G u, f t = _
  rw [← map_orderEmbOfFin_univ (Sset G u) (card_S9 hu), sum_map]
  rfl

theorem sum_T12 {u : Fin 22} (hu : G.degree u = 9) (f : Fin 22 → ℤ) :
    ∑ t, ab G u t * f t = ∑ w : Fin 12, f (tv9 hu w) := by
  have e : ∀ t, ab G u t * f t = if t ≠ u ∧ ¬ G.Adj u t then f t else 0 := fun t => by
    rw [ab_eq]; split_ifs <;> simp
  rw [sum_congr rfl fun t _ => e t, ← sum_filter]
  show ∑ t ∈ Tset G u, f t = _
  rw [← map_orderEmbOfFin_univ (Tset G u) (card_T12 hu), sum_map]
  rfl

theorem sum_split9 {u : Fin 22} (hu : G.degree u = 9) (f : Fin 22 → ℤ) :
    ∑ t, f t = f u + ∑ i : Fin 9, f (sv9 hu i) + ∑ w : Fin 12, f (tv9 hu w) := by
  rw [← sum_S9 hu f, ← sum_T12 hu f]
  have h := sum_split (G := G) u f
  linarith

theorem cRR_split9 {u : Fin 22} (hu : G.degree u = 9) (x y : Fin 22) :
    cRR G x y = ar G x u * ar G y u + ∑ i : Fin 9, ar G x (sv9 hu i) * ar G y (sv9 hu i) +
      ∑ w : Fin 12, ar G x (tv9 hu w) * ar G y (tv9 hu w) :=
  sum_split9 hu fun w => ar G x w * ar G y w

theorem sv9_mem {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : sv9 hu i ∈ Sset G u :=
  orderEmbOfFin_mem _ _ _

theorem tv9_mem {u : Fin 22} (hu : G.degree u = 9) (w : Fin 12) : tv9 hu w ∈ Tset G u :=
  orderEmbOfFin_mem _ _ _

theorem adj_sv9 {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : G.Adj u (sv9 hu i) :=
  (mem_filter.1 (sv9_mem hu i)).2

theorem tv9_prop {u : Fin 22} (hu : G.degree u = 9) (w : Fin 12) : tv9 hu w ≠ u ∧ ¬ G.Adj u (tv9 hu w) :=
  (mem_filter.1 (tv9_mem hu w)).2

theorem ar_sv9 {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : ar G u (sv9 hu i) = 1 := by
  simp [ar, adj_sv9 hu i]

theorem ar_sv9_u {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : ar G (sv9 hu i) u = 1 := by
  rw [ar_symm]; exact ar_sv9 hu i

theorem ab_tv9 {u : Fin 22} (hu : G.degree u = 9) (w : Fin 12) : ab G u (tv9 hu w) = 1 := by
  rw [ab_eq]; exact ite_eq_left (tv9_prop hu w)

theorem ar_tv9_u {u : Fin 22} (hu : G.degree u = 9) (w : Fin 12) : ar G (tv9 hu w) u = 0 := by
  rw [ar_symm]; simp [ar, (tv9_prop hu w).2]

theorem sv9_ne_tv9 {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) (w : Fin 12) : sv9 hu i ≠ tv9 hu w :=
  fun h => (tv9_prop hu w).2 (h ▸ adj_sv9 hu i)

def qd {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : ℕ := (tdef G u (sv9 hu i)).toNat

def Ad9 {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : Finset (Fin 9) :=
  univ.filter fun j => G.Adj (sv9 hu i) (sv9 hu j)

def Xd9 {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) : Finset (Fin 12) :=
  univ.filter fun w => G.Adj (sv9 hu i) (tv9 hu w)

def Yd9 {u : Fin 22} (hu : G.degree u = 9) (w : Fin 12) : Finset (Fin 12) :=
  univ.filter fun v => G.Adj (tv9 hu w) (tv9 hu v)

def Dd9 {u : Fin 22} (hu : G.degree u = 9) (i j : Fin 9) : ℕ := (tdef G (sv9 hu i) (sv9 hu j)).toNat

theorem colX9 {u : Fin 22} (hu : G.degree u = 9) (w : Fin 12) :
    (univ.filter fun j => w ∈ Xd9 hu j) = univ.filter fun j => G.Adj (tv9 hu w) (sv9 hu j) := by
  exact filter_congr fun j _ => by simp only [Xd9, mem_filter, mem_univ, true_and]; exact G.adj_comm _ _

theorem qd_eq (hG : Valid G) {u : Fin 22} (hu : G.degree u = 9) (i : Fin 9) :
    (qd hu i : ℤ) = tdef G u (sv9 hu i) :=
  Int.toNat_of_nonneg (tdef_nonneg' hG u (sv9 hu i))

theorem Dd9_eq (hG : Valid G) {u : Fin 22} (hu : G.degree u = 9) (i j : Fin 9) :
    (Dd9 hu i j : ℤ) = tdef G (sv9 hu i) (sv9 hu j) :=
  Int.toNat_of_nonneg (tdef_nonneg' hG (sv9 hu i) (sv9 hu j))

theorem degR9 (h : ∀ v, G.degree v = 9) (v : Fin 22) : degR G v = 9 := by
  rw [degree_card G v, h v]; norm_num

section Fields

variable (hG : Valid G) (h : ∀ v, G.degree v = 9) {u : Fin 22} (hR : redLoss G u = 3)
include hG h hR

theorem f9q : ∑ i, qd (h u) i = 3 := by
  have e : ∑ i : Fin 9, tdef G u (sv9 (h u) i) = 3 := by
    have hs := sum_S9 (h u) (fun t => tdef G u t)
    rw [← hs]; exact hR
  have : ((∑ i, qd (h u) i : ℕ) : ℤ) = 3 := by
    push_cast; rw [← e]; exact sum_congr rfl fun i _ => qd_eq hG (h u) i
  exact_mod_cast this

omit hR in
theorem f9A (i : Fin 9) : (Ad9 (h u) i).card + qd (h u) i = 3 := by
  have hA : ((Ad9 (h u) i).card : ℤ) = ∑ j, ar G (sv9 (h u) i) (sv9 (h u) j) := cardAr _ _
  have hc : cRR G u (sv9 (h u) i) = ∑ j, ar G (sv9 (h u) i) (sv9 (h u) j) := by
    rw [cRR, sum_S9 (h u)]
  have hq := q_def u (sv9 (h u) i) (ar_sv9 (h u) i)
  have hqd := qd_eq hG (h u) i
  omega

omit hR in
theorem f9X (i : Fin 9) : (Xd9 (h u) i).card = 5 + qd (h u) i := by
  have h1 : ((Xd9 (h u) i).card : ℤ) = No7.qT G u (sv9 (h u) i) := by
    rw [Xd9, cardAr, No7.qT, sum_T12 (h u)]
    exact sum_congr rfl fun w _ => by rw [ar_symm]
  have hc := c_eq (degR9 h) u (sv9 (h u) i) (ar_sv9 (h u) i)
  have hqd := qd_eq hG (h u) i
  omega

theorem f9col (w : Fin 12) : (univ.filter fun i => w ∈ Xd9 (h u) i).card = 4 := by
  have h1 : ((univ.filter fun i => w ∈ Xd9 (h u) i).card : ℤ) = cRR G u (tv9 (h u) w) := by
    rw [colX9 (h u) w, cardAr, cRR, sum_S9 (h u)]
  have := column4 hG (degR9 h) u hR (tv9 (h u) w) (ab_tv9 (h u) w)
  omega

theorem f9Y (w : Fin 12) : (Yd9 (h u) w).card = 5 := by
  have h1 : ((Yd9 (h u) w).card : ℤ) = No7.qT G u (tv9 (h u) w) := by
    rw [Yd9, cardAr, No7.qT, sum_T12 (h u)]
    exact sum_congr rfl fun v _ => by rw [ar_symm]
  have := star5 hG (degR9 h) u hR (tv9 (h u) w) (ab_tv9 (h u) w)
  omega

omit hR in
theorem f9Dle (i : Fin 9) : ∑ j, Dd9 (h u) i j + qd (h u) i ≤ 3 := by
  have hl := delta_le hG (degR9 h) u (sv9 (h u) i)
  have hd : delta G u (sv9 (h u) i) = ∑ j : Fin 9, tdef G (sv9 (h u) i) (sv9 (h u) j) := by
    rw [delta, sum_S9 (h u)]
  have hc : ((∑ j, Dd9 (h u) i j : ℕ) : ℤ) = ∑ j : Fin 9, tdef G (sv9 (h u) i) (sv9 (h u) j) := by
    push_cast; exact sum_congr rfl fun j _ => Dd9_eq hG (h u) i j
  have hqd := qd_eq hG (h u) i
  omega

omit hR in
theorem f9SS (i j : Fin 9) (hij : i ≠ j) :
    (Xd9 (h u) i ∩ Xd9 (h u) j).card + (Ad9 (h u) i ∩ Ad9 (h u) j).card + Dd9 (h u) i j + 1 =
      if j ∈ Ad9 (h u) i then 3 else 4 := by
  have e := cRR_split9 (h u) (sv9 (h u) i) (sv9 (h u) j)
  rw [ar_sv9_u (h u) i, ar_sv9_u (h u) j, one_mul] at e
  have h1 : ((Ad9 (h u) i ∩ Ad9 (h u) j).card : ℤ) =
      ∑ k, ar G (sv9 (h u) i) (sv9 (h u) k) * ar G (sv9 (h u) j) (sv9 (h u) k) := cardAr2 _ _ _
  have h2 : ((Xd9 (h u) i ∩ Xd9 (h u) j).card : ℤ) =
      ∑ v, ar G (sv9 (h u) i) (tv9 (h u) v) * ar G (sv9 (h u) j) (tv9 (h u) v) := cardAr2 _ _ _
  have hne : sv9 (h u) i ≠ sv9 (h u) j := (sv9 (h u)).injective.ne hij
  have t := tdef_pair (degR9 h) hne
  have hD := Dd9_eq hG (h u) i j
  have hj : j ∈ Ad9 (h u) i ↔ G.Adj (sv9 (h u) i) (sv9 (h u) j) := by simp [Ad9]
  by_cases a : G.Adj (sv9 (h u) i) (sv9 (h u) j)
  · rw [ite_eq_left (hj.2 a)]
    have har : ar G (sv9 (h u) i) (sv9 (h u) j) = 1 := by simp [ar, a]
    rw [har] at t
    omega
  · rw [ite_eq_right (fun hh => a (hj.1 hh))]
    have har : ar G (sv9 (h u) i) (sv9 (h u) j) = 0 := by simp [ar, a]
    rw [har] at t
    omega

omit hR in

theorem f9ST (i : Fin 9) (w : Fin 12) :
    (Ad9 (h u) i ∩ univ.filter fun j => w ∈ Xd9 (h u) j).card + (Xd9 (h u) i ∩ Yd9 (h u) w).card ≤
      if w ∈ Xd9 (h u) i then 3 else 4 := by
  have e := cRR_split9 (h u) (sv9 (h u) i) (tv9 (h u) w)
  rw [ar_tv9_u (h u) w, mul_zero, zero_add] at e
  rw [colX9 (h u) w]
  have h1 : ((Ad9 (h u) i ∩ univ.filter fun j => G.Adj (tv9 (h u) w) (sv9 (h u) j)).card : ℤ) =
      ∑ j, ar G (sv9 (h u) i) (sv9 (h u) j) * ar G (tv9 (h u) w) (sv9 (h u) j) := cardAr2 _ _ _
  have h2 : ((Xd9 (h u) i ∩ Yd9 (h u) w).card : ℤ) =
      ∑ v, ar G (sv9 (h u) i) (tv9 (h u) v) * ar G (tv9 (h u) w) (tv9 (h u) v) := cardAr2 _ _ _
  have hw : w ∈ Xd9 (h u) i ↔ G.Adj (sv9 (h u) i) (tv9 (h u) w) := by simp [Xd9]
  have hne := sv9_ne_tv9 (h u) i w
  by_cases a : G.Adj (sv9 (h u) i) (tv9 (h u) w)
  · rw [ite_eq_left (hw.2 a)]
    have := codeg_red hG hne a
    omega
  · rw [ite_eq_right (fun hh => a (hw.1 hh))]
    have := codeg_blue hG hne a
    have hdi := degR9 h (sv9 (h u) i)
    have hdw := degR9 h (tv9 (h u) w)
    omega

omit hR in

theorem f9TT (w v : Fin 12) (hwv : w ≠ v) :
    ((univ.filter fun i => w ∈ Xd9 (h u) i) ∩ univ.filter fun i => v ∈ Xd9 (h u) i).card +
      (Yd9 (h u) w ∩ Yd9 (h u) v).card ≤ if v ∈ Yd9 (h u) w then 3 else 4 := by
  have e := cRR_split9 (h u) (tv9 (h u) w) (tv9 (h u) v)
  rw [ar_tv9_u (h u) w, zero_mul, zero_add] at e
  rw [colX9 (h u) w, colX9 (h u) v]
  have h1 : (((univ.filter fun i => G.Adj (tv9 (h u) w) (sv9 (h u) i)) ∩
      univ.filter fun i => G.Adj (tv9 (h u) v) (sv9 (h u) i)).card : ℤ) =
      ∑ k, ar G (tv9 (h u) w) (sv9 (h u) k) * ar G (tv9 (h u) v) (sv9 (h u) k) := cardAr2 _ _ _
  have h2 : ((Yd9 (h u) w ∩ Yd9 (h u) v).card : ℤ) =
      ∑ x, ar G (tv9 (h u) w) (tv9 (h u) x) * ar G (tv9 (h u) v) (tv9 (h u) x) := cardAr2 _ _ _
  have hb : v ∈ Yd9 (h u) w ↔ G.Adj (tv9 (h u) w) (tv9 (h u) v) := by simp [Yd9]
  have hne : tv9 (h u) w ≠ tv9 (h u) v := (tv9 (h u)).injective.ne hwv
  by_cases a : G.Adj (tv9 (h u) w) (tv9 (h u) v)
  · rw [ite_eq_left (hb.2 a)]
    have := codeg_red hG hne a
    omega
  · rw [ite_eq_right (fun hh => a (hb.1 hh))]
    have := codeg_blue hG hne a
    have hdw := degR9 h (tv9 (h u) w)
    have hdv := degR9 h (tv9 (h u) v)
    omega

end Fields

def witOf9 (hG : Valid G) (h : ∀ v, G.degree v = 9) {u : Fin 22} (hR : redLoss G u = 3) : Wit9 where
  q := qd (h u)
  A := Ad9 (h u)
  X := Xd9 (h u)
  Y := Yd9 (h u)
  D := Dd9 (h u)
  hq := f9q hG h hR
  hAsymm i j := by simp only [Ad9, mem_filter, mem_univ, true_and]; exact G.adj_comm _ _
  hAirr i := by simp only [Ad9, mem_filter, mem_univ, true_and]; exact G.irrefl
  hAcard := f9A hG h
  hX := f9X hG h
  hcol := f9col hG h hR
  hYirr w := by simp only [Yd9, mem_filter, mem_univ, true_and]; exact G.irrefl
  hYsymm w v := by simp only [Yd9, mem_filter, mem_univ, true_and]; exact G.adj_comm _ _
  hYcard := f9Y hG h hR
  hDsymm i j := by simp only [Dd9]; rw [tdef_symm (V := Fin Cell.N) G]
  hDdiag i := by simp [Dd9, tdef_self]
  hDle := f9Dle hG h
  hSS := f9SS hG h
  hST := f9ST hG h
  hTT := f9TT hG h

theorem exists_wit9 (hG : Valid G) (h : ∀ v, G.degree v = 9) : Nonempty Wit9 := by
  obtain ⟨u, hR⟩ := root_exists hG (degR9 h)
  exact ⟨witOf9 hG h hR⟩

end No9

end LeapsInBounds.Proofs.BookRamsey4722
