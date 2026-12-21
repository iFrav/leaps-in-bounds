module

public import LeapsInBounds.Proofs.BookRamsey4722.No7Root
public import LeapsInBounds.Proofs.BookRamsey4722.No7WitCore

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

namespace No7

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
  rw [← sum_ab (G := G) u, Tset, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_congr rfl fun x _ => by rw [ab_eq]; split_ifs <;> simp

theorem card_S7 {u : Fin 22} (hu : G.degree u = 7) : (Sset G u).card = 7 := (card_Sset u).trans hu

theorem card_T14 {u : Fin 22} (hu : G.degree u = 7) : (Tset G u).card = 14 := by
  have h := card_Tset (G := G) u
  rw [degree_card G u, hu] at h
  omega

def sv {u : Fin 22} (hu : G.degree u = 7) : Fin 7 ↪o Fin 22 := (Sset G u).orderEmbOfFin (card_S7 hu)

def tv {u : Fin 22} (hu : G.degree u = 7) : Fin 14 ↪o Fin 22 := (Tset G u).orderEmbOfFin (card_T14 hu)

theorem sum_S {u : Fin 22} (hu : G.degree u = 7) (f : Fin 22 → ℤ) :
    ∑ t, ar G u t * f t = ∑ i : Fin 7, f (sv hu i) := by
  have e : ∀ t, ar G u t * f t = if G.Adj u t then f t else 0 := fun t => by
    simp only [ar]; split_ifs <;> simp
  rw [sum_congr rfl fun t _ => e t, ← sum_filter]
  show ∑ t ∈ Sset G u, f t = _
  rw [← map_orderEmbOfFin_univ (Sset G u) (card_S7 hu), sum_map]
  rfl

theorem sum_T {u : Fin 22} (hu : G.degree u = 7) (f : Fin 22 → ℤ) :
    ∑ t, ab G u t * f t = ∑ w : Fin 14, f (tv hu w) := by
  have e : ∀ t, ab G u t * f t = if t ≠ u ∧ ¬ G.Adj u t then f t else 0 := fun t => by
    rw [ab_eq]; split_ifs <;> simp
  rw [sum_congr rfl fun t _ => e t, ← sum_filter]
  show ∑ t ∈ Tset G u, f t = _
  rw [← map_orderEmbOfFin_univ (Tset G u) (card_T14 hu), sum_map]
  rfl

theorem sum_split {u : Fin 22} (hu : G.degree u = 7) (f : Fin 22 → ℤ) :
    ∑ t, f t = f u + ∑ i : Fin 7, f (sv hu i) + ∑ w : Fin 14, f (tv hu w) := by
  rw [← sum_S hu f, ← sum_T hu f]
  have e : ∀ t, f t = ab G u t * f t + ar G u t * f t + (if t = u then f t else 0) := fun t => by
    have p := partition (G := G) u t
    by_cases h : t = u
    · rw [ite_eq_left h] at p; rw [ite_eq_left h]; linear_combination (-(f t)) * p
    · rw [ite_eq_right h] at p; rw [ite_eq_right h]; linear_combination (-(f t)) * p
  calc ∑ t, f t = ∑ t, (ab G u t * f t + ar G u t * f t + (if t = u then f t else 0)) :=
        sum_congr rfl fun t _ => e t
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ u)]; ring

theorem cRR_split3 {u : Fin 22} (hu : G.degree u = 7) (x y : Fin 22) :
    cRR G x y = ar G x u * ar G y u + ∑ i : Fin 7, ar G x (sv hu i) * ar G y (sv hu i) +
      ∑ w : Fin 14, ar G x (tv hu w) * ar G y (tv hu w) :=
  sum_split hu fun w => ar G x w * ar G y w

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

theorem sv_mem {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : sv hu i ∈ Sset G u :=
  orderEmbOfFin_mem _ _ _

theorem tv_mem {u : Fin 22} (hu : G.degree u = 7) (w : Fin 14) : tv hu w ∈ Tset G u :=
  orderEmbOfFin_mem _ _ _

theorem adj_sv {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : G.Adj u (sv hu i) :=
  (mem_filter.1 (sv_mem hu i)).2

theorem tv_prop {u : Fin 22} (hu : G.degree u = 7) (w : Fin 14) : tv hu w ≠ u ∧ ¬ G.Adj u (tv hu w) :=
  (mem_filter.1 (tv_mem hu w)).2

theorem ar_sv {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : ar G u (sv hu i) = 1 := by
  simp [ar, adj_sv hu i]

theorem ar_sv_u {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : ar G (sv hu i) u = 1 := by
  rw [ar_symm]; exact ar_sv hu i

theorem ab_tv {u : Fin 22} (hu : G.degree u = 7) (w : Fin 14) : ab G u (tv hu w) = 1 := by
  rw [ab_eq]; exact ite_eq_left (tv_prop hu w)

theorem ar_tv_u {u : Fin 22} (hu : G.degree u = 7) (w : Fin 14) : ar G (tv hu w) u = 0 := by
  rw [ar_symm]; simp [ar, (tv_prop hu w).2]

theorem sv_ne_tv {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) (w : Fin 14) : sv hu i ≠ tv hu w :=
  fun h => (tv_prop hu w).2 (h ▸ adj_sv hu i)

theorem hdegR (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) (v : Fin 22) : 7 ≤ degR G v ∧ degR G v ≤ 10 := by
  rw [degree_card G v]; exact_mod_cast hdeg v

theorem huR {u : Fin 22} (hu : G.degree u = 7) : degR G u = 7 := by
  simp [degree_card G u, hu]

def dd {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : ℕ := G.degree (sv hu i)

def Ad {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : Finset (Fin 7) :=
  univ.filter fun j => G.Adj (sv hu i) (sv hu j)

def Xd {u : Fin 22} (hu : G.degree u = 7) (i : Fin 7) : Finset (Fin 14) :=
  univ.filter fun w => G.Adj (sv hu i) (tv hu w)

def Bd {u : Fin 22} (hu : G.degree u = 7) (w : Fin 14) : Finset (Fin 14) :=
  univ.filter fun v => G.Adj (tv hu w) (tv hu v)

theorem colX {u : Fin 22} (hu : G.degree u = 7) (w : Fin 14) :
    (univ.filter fun j => w ∈ Xd hu j) = univ.filter fun j => G.Adj (tv hu w) (sv hu j) := by
  exact filter_congr fun j _ => by simp only [Xd, mem_filter, mem_univ, true_and]; exact G.adj_comm _ _

theorem fX (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (i : Fin 7) : (Xd hu i).card = 6 := by
  have h1 : ((Xd hu i).card : ℤ) = qT G u (sv hu i) := by
    rw [Xd, cardAr, qT, sum_T hu]
    exact sum_congr rfl fun w _ => by rw [ar_symm]
  have := (corollaryA1 hG (hdegR hdeg) u (huR hu)).2.1 (sv hu i) (ar_sv hu i)
  omega

theorem fA (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (i : Fin 7) : (Ad hu i).card = dd hu i - 7 := by
  have e : degR G (sv hu i) = ar G (sv hu i) u + ∑ j, ar G (sv hu i) (sv hu j) +
      ∑ w, ar G (sv hu i) (tv hu w) := sum_split hu fun t => ar G (sv hu i) t
  have hA : ((Ad hu i).card : ℤ) = ∑ j, ar G (sv hu i) (sv hu j) := cardAr _ _
  have hX : ((Xd hu i).card : ℤ) = ∑ w, ar G (sv hu i) (tv hu w) := cardAr _ _
  have h6 := fX hG hdeg hu i
  have h1 := ar_sv_u hu i
  have hd := degree_card G (sv hu i)
  have h7 := (hdeg (sv hu i)).1
  have hdd : dd hu i = G.degree (sv hu i) := rfl
  omega

theorem fcol (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (w : Fin 14) : (univ.filter fun i => w ∈ Xd hu i).card = 3 := by
  have h1 : ((univ.filter fun i => w ∈ Xd hu i).card : ℤ) = cRR G u (tv hu w) := by
    rw [colX hu w, cardAr, cRR, sum_S hu]
  have := ((corollaryA1 hG (hdegR hdeg) u (huR hu)).1 (tv hu w) (ab_tv hu w)).2.1
  omega

theorem fB (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (w : Fin 14) : (Bd hu w).card = 7 := by
  have e : degR G (tv hu w) = ar G (tv hu w) u + ∑ i, ar G (tv hu w) (sv hu i) +
      ∑ v, ar G (tv hu w) (tv hu v) := sum_split hu fun t => ar G (tv hu w) t
  have hB : ((Bd hu w).card : ℤ) = ∑ v, ar G (tv hu w) (tv hu v) := cardAr _ _
  have hS : ((univ.filter fun i => G.Adj (tv hu w) (sv hu i)).card : ℤ) = ∑ i, ar G (tv hu w) (sv hu i) :=
    cardAr _ _
  have hc := fcol hG hdeg hu w
  rw [colX hu w] at hc
  have h10 := ((corollaryA1 hG (hdegR hdeg) u (huR hu)).1 (tv hu w) (ab_tv hu w)).1
  have h0 := ar_tv_u hu w
  omega

theorem fST (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (i : Fin 7) (w : Fin 14) :
    (Ad hu i ∩ univ.filter fun j => w ∈ Xd hu j).card + (Xd hu i ∩ Bd hu w).card ≤
      if w ∈ Xd hu i then 3 else dd hu i - 4 := by
  have e := cRR_split3 hu (sv hu i) (tv hu w)
  rw [ar_tv_u hu w, mul_zero, zero_add] at e
  rw [colX hu w]
  have h1 : ((Ad hu i ∩ univ.filter fun j => G.Adj (tv hu w) (sv hu j)).card : ℤ) =
      ∑ j, ar G (sv hu i) (sv hu j) * ar G (tv hu w) (sv hu j) := cardAr2 _ _ _
  have h2 : ((Xd hu i ∩ Bd hu w).card : ℤ) = ∑ v, ar G (sv hu i) (tv hu v) * ar G (tv hu w) (tv hu v) :=
    cardAr2 _ _ _
  have hw : w ∈ Xd hu i ↔ G.Adj (sv hu i) (tv hu w) := by simp [Xd]
  have hne := sv_ne_tv hu i w
  by_cases a : G.Adj (sv hu i) (tv hu w)
  · rw [ite_eq_left (hw.2 a)]
    have := codeg_red hG hne a
    omega
  · rw [ite_eq_right (fun h => a (hw.1 h))]
    have := codeg_blue hG hne a
    have h10 := ((corollaryA1 hG (hdegR hdeg) u (huR hu)).1 (tv hu w) (ab_tv hu w)).1
    have hd := degree_card G (sv hu i)
    have h7 := (hdeg (sv hu i)).1
    have hdd : dd hu i = G.degree (sv hu i) := rfl
    omega

theorem fSS (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (i j : Fin 7) (hij : i ≠ j) :
    (Xd hu i ∩ Xd hu j).card + (Ad hu i ∩ Ad hu j).card + 1 ≤
      if j ∈ Ad hu i then 3 else dd hu i + dd hu j - 14 := by
  have e := cRR_split3 hu (sv hu i) (sv hu j)
  rw [ar_sv_u hu i, ar_sv_u hu j, one_mul] at e
  have h1 : ((Ad hu i ∩ Ad hu j).card : ℤ) = ∑ k, ar G (sv hu i) (sv hu k) * ar G (sv hu j) (sv hu k) :=
    cardAr2 _ _ _
  have h2 : ((Xd hu i ∩ Xd hu j).card : ℤ) = ∑ v, ar G (sv hu i) (tv hu v) * ar G (sv hu j) (tv hu v) :=
    cardAr2 _ _ _
  have hj : j ∈ Ad hu i ↔ G.Adj (sv hu i) (sv hu j) := by simp [Ad]
  have hne : sv hu i ≠ sv hu j := (sv hu).injective.ne hij
  by_cases a : G.Adj (sv hu i) (sv hu j)
  · rw [ite_eq_left (hj.2 a)]
    have := codeg_red hG hne a
    omega
  · rw [ite_eq_right (fun h => a (hj.1 h))]
    have := codeg_blue hG hne a
    have hdi := degree_card G (sv hu i)
    have hdj := degree_card G (sv hu j)
    have h7i := (hdeg (sv hu i)).1
    have h7j := (hdeg (sv hu j)).1
    have hddi : dd hu i = G.degree (sv hu i) := rfl
    have hddj : dd hu j = G.degree (sv hu j) := rfl
    omega

theorem fTT (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7)
    (w v : Fin 14) (hwv : w ≠ v) :
    ((univ.filter fun i => w ∈ Xd hu i) ∩ univ.filter fun i => v ∈ Xd hu i).card + (Bd hu w ∩ Bd hu v).card =
      if v ∈ Bd hu w then 3 else 6 := by
  have e := cRR_split3 hu (tv hu w) (tv hu v)
  rw [ar_tv_u hu w, zero_mul, zero_add] at e
  rw [colX hu w, colX hu v]
  have h1 : (((univ.filter fun i => G.Adj (tv hu w) (sv hu i)) ∩ univ.filter fun i => G.Adj (tv hu v) (sv hu i)).card
      : ℤ) = ∑ k, ar G (tv hu w) (sv hu k) * ar G (tv hu v) (sv hu k) := cardAr2 _ _ _
  have h2 : ((Bd hu w ∩ Bd hu v).card : ℤ) = ∑ x, ar G (tv hu w) (tv hu x) * ar G (tv hu v) (tv hu x) :=
    cardAr2 _ _ _
  have hb : v ∈ Bd hu w ↔ G.Adj (tv hu w) (tv hu v) := by simp [Bd]
  have hne : tv hu w ≠ tv hu v := (tv hu).injective.ne hwv
  have A1 := corollaryA1 hG (hdegR hdeg) u (huR hu)
  have hA := A1.2.2 (tv hu w) (tv hu v) hne (ab_tv hu w) (ab_tv hu v)
  have hdw := (A1.1 (tv hu w) (ab_tv hu w)).1
  have hdv := (A1.1 (tv hu v) (ab_tv hu v)).1
  by_cases a : G.Adj (tv hu w) (tv hu v)
  · rw [ite_eq_left (hb.2 a)]
    have har : ar G (tv hu w) (tv hu v) = 1 := by simp [ar, a]
    rw [har, hdw, hdv] at hA
    norm_num at hA
    omega
  · rw [ite_eq_right (fun h => a (hb.1 h))]
    have har : ar G (tv hu w) (tv hu v) = 0 := by simp [ar, a]
    rw [har, hdw, hdv] at hA
    norm_num at hA
    omega

def witOf (hG : Valid G) (hdeg : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) {u : Fin 22} (hu : G.degree u = 7) :
    Wit where
  d := dd hu
  A := Ad hu
  X := Xd hu
  B := Bd hu
  hd i := hdeg (sv hu i)
  hAsymm i j := by simp only [Ad, mem_filter, mem_univ, true_and]; exact G.adj_comm _ _
  hAirr i := by simp only [Ad, mem_filter, mem_univ, true_and]; exact G.irrefl
  hAcard := fA hG hdeg hu
  hX := fX hG hdeg hu
  hcol := fcol hG hdeg hu
  hBirr w := by simp only [Bd, mem_filter, mem_univ, true_and]; exact G.irrefl
  hBsymm w v := by simp only [Bd, mem_filter, mem_univ, true_and]; exact G.adj_comm _ _
  hBcard := fB hG hdeg hu
  hST := fST hG hdeg hu
  hTT := fTT hG hdeg hu
  hSS := fSS hG hdeg hu

end No7

end LeapsInBounds.Proofs.BookRamsey4722
