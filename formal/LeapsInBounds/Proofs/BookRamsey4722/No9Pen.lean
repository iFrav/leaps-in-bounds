module

public import LeapsInBounds.Proofs.BookRamsey4722.No7Root

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

namespace No9

def redLoss (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) : ℤ := ∑ v, ar G u v * tdef G u v

def blueLoss (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) : ℤ := ∑ v, ab G u v * tdef G u v

def eH (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) : ℤ := ∑ v, ar G u v * cRR G u v

def tri (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u v w : Fin 22) : ℤ := ar G u v * ar G u w * ar G v w

def cS (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u i j : Fin 22) : ℤ := ∑ x, ar G u x * ar G i x * ar G j x

def cT (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u i j : Fin 22) : ℤ := ∑ x, ab G u x * ar G i x * ar G j x

def Bm (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u i j : Fin 22) : ℤ := 3 - ar G i j - cS G u i j

def delta (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u i : Fin 22) : ℤ := ∑ j, ar G u j * tdef G i j

def P3 (f : Fin 22 → Fin 22 → Fin 22 → ℤ) (a b c : Fin 22) : ℤ := if a < b ∧ b < c then f a b c else 0

theorem sum_pairs (f : Fin 22 → Fin 22 → ℤ) (hs : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 0) :
    ∑ a, ∑ b, f a b = 2 * ∑ a, ∑ b, if a < b then f a b else 0 := by
  have pt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.mpr h.le, hs a b]
  have sw : ∑ a, ∑ b, (if b < a then f b a else 0) = ∑ a, ∑ b, (if a < b then f a b else 0) := sum_comm
  calc ∑ a, ∑ b, f a b = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0)) :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => pt a b
    _ = _ := by simp only [sum_add_distrib, sw]; ring

theorem sum_swap_in (F : Fin 22 → Fin 22 → Fin 22 → ℤ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl fun _ _ => sum_comm

theorem sum_swap_out (F : Fin 22 → Fin 22 → Fin 22 → ℤ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := sum_comm

theorem sum_triples (f : Fin 22 → Fin 22 → Fin 22 → ℤ)
    (h1 : ∀ a b c, f a b c = f b a c) (h2 : ∀ a b c, f a b c = f a c b)
    (z1 : ∀ a c, f a a c = 0) (z2 : ∀ a b, f a b b = 0) (z3 : ∀ a b, f a b a = 0) :
    ∑ a, ∑ b, ∑ c, f a b c = 6 * ∑ a, ∑ b, ∑ c, P3 f a b c := by
  have pt : ∀ a b c, f a b c = P3 f a b c + P3 f a c b + P3 f b a c + P3 f b c a + P3 f c a b + P3 f c b a := by
    intro a b c
    have e1 : f a c b = f a b c := (h2 a b c).symm
    have e2 : f b a c = f a b c := (h1 a b c).symm
    have e3 : f b c a = f a b c := by rw [h2 b c a, ← h1 a b c]
    have e4 : f c a b = f a b c := by rw [h1 c a b, ← h2 a b c]
    have e5 : f c b a = f a b c := by rw [h2 c b a, e4]
    have r1 : P3 f a c b = if a < c ∧ c < b then f a b c else 0 := by simp only [P3, e1]
    have r2 : P3 f b a c = if b < a ∧ a < c then f a b c else 0 := by simp only [P3, e2]
    have r3 : P3 f b c a = if b < c ∧ c < a then f a b c else 0 := by simp only [P3, e3]
    have r4 : P3 f c a b = if c < a ∧ a < b then f a b c else 0 := by simp only [P3, e4]
    have r5 : P3 f c b a = if c < b ∧ b < a then f a b c else 0 := by simp only [P3, e5]
    rw [r1, r2, r3, r4, r5]
    by_cases hd : a = b ∨ b = c ∨ a = c
    · have z : f a b c = 0 := by
        rcases hd with h | h | h <;> subst h
        · exact z1 _ _
        · exact z2 _ _
        · exact z3 _ _
      simp [P3, z]
    · simp only [not_or] at hd
      obtain ⟨hab, hbc, hac⟩ := hd
      have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
      have hbc' : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
      have hac' : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
      simp only [P3, Fin.lt_def]
      generalize f a b c = t
      split_ifs <;> omega
  have t1 : ∑ a, ∑ b, ∑ c, P3 f a c b = ∑ a, ∑ b, ∑ c, P3 f a b c := sum_swap_in fun a b c => P3 f a c b
  have t2 : ∑ a, ∑ b, ∑ c, P3 f b a c = ∑ a, ∑ b, ∑ c, P3 f a b c := sum_swap_out fun a b c => P3 f b a c
  have t3 : ∑ a, ∑ b, ∑ c, P3 f b c a = ∑ a, ∑ b, ∑ c, P3 f a b c :=
    (sum_swap_out fun a b c => P3 f b c a).trans (sum_swap_in fun b a c => P3 f b c a)
  have t4 : ∑ a, ∑ b, ∑ c, P3 f c a b = ∑ a, ∑ b, ∑ c, P3 f a b c :=
    (sum_swap_in fun a b c => P3 f c a b).trans (sum_swap_out fun a c b => P3 f c a b)
  have t5 : ∑ a, ∑ b, ∑ c, P3 f c b a = ∑ a, ∑ b, ∑ c, P3 f a b c :=
    ((sum_swap_in fun a b c => P3 f c b a).trans (sum_swap_out fun a c b => P3 f c b a)).trans
      (sum_swap_in fun c a b => P3 f c b a)
  calc ∑ a, ∑ b, ∑ c, f a b c
      = ∑ a, ∑ b, ∑ c, (P3 f a b c + P3 f a c b + P3 f b a c + P3 f b c a + P3 f c a b + P3 f c b a) :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => pt a b c
    _ = 6 * ∑ a, ∑ b, ∑ c, P3 f a b c := by
        simp only [sum_add_distrib]; rw [t1, t2, t3, t4, t5]; ring

theorem tri_bac (a b c : Fin 22) : tri G a b c = tri G b a c := by
  simp only [tri]; rw [ar_symm G b a]; ring

theorem tri_acb (a b c : Fin 22) : tri G a b c = tri G a c b := by
  simp only [tri]; rw [ar_symm G c b]; ring

theorem tri_aac (a c : Fin 22) : tri G a a c = 0 := by simp [tri, ar_self]
theorem tri_abb (a b : Fin 22) : tri G a b b = 0 := by simp [tri, ar_self]
theorem tri_aba (a b : Fin 22) : tri G a b a = 0 := by simp [tri, ar_self]

theorem eH_eq (u : Fin 22) : eH G u = ∑ v, ∑ w, tri G u v w := by
  simp only [eH, cRR, mul_sum, tri]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

theorem eH_even (u : Fin 22) : ∃ E, eH G u = 2 * E :=
  ⟨_, (eH_eq u).trans (sum_pairs (fun v w => tri G u v w) (fun a b => tri_acb u a b) (fun a => tri_abb u a))⟩

theorem tdef_self (u : Fin 22) : tdef G u u = 0 := by simp [tdef, ar_self, ab_self]

theorem rho3 (h9 : ∀ v, degR G v = 9) (u : Fin 22) : rhoAct G u = 3 := by
  rw [rowSum_eq]
  have e1 : ∑ v : Fin 22, degR G v = 198 := by simp [h9]
  have e2 : ∑ w, ar G u w * degR G w = 81 := by
    simp only [h9]; rw [← sum_mul]; change degR G u * 9 = 81; rw [h9]; norm_num
  rw [e1, e2, h9 u]; norm_num

theorem rho_split (u : Fin 22) : rhoAct G u = redLoss G u + blueLoss G u := by
  have h := sum_split (G := G) u (fun v => tdef G u v)
  simp only [tdef_self, zero_add] at h
  rw [rhoAct, h]; rfl

theorem redLoss_nonneg (hG : Valid G) (u : Fin 22) : 0 ≤ redLoss G u :=
  sum_nonneg fun v _ => mul_nonneg (No7.ar_nonneg u v) (tdef_nonneg' hG u v)

theorem blueLoss_nonneg (hG : Valid G) (u : Fin 22) : 0 ≤ blueLoss G u :=
  sum_nonneg fun v _ => mul_nonneg (No7.ab_nonneg u v) (tdef_nonneg' hG u v)

theorem q_def (u i : Fin 22) (hi : ar G u i = 1) : tdef G u i = 3 - cRR G u i := by
  have adj : G.Adj u i := by
    by_contra h; simp [ar, h] at hi
  have h := (counts_red (V := Fin Cell.N) G (G.ne_of_adj adj) adj).1
  linarith [CR_eq]

theorem redLoss_eq (h9 : ∀ v, degR G v = 9) (u : Fin 22) : redLoss G u = 27 - eH G u := by
  have pt : ∀ v, ar G u v * tdef G u v = 3 * ar G u v - ar G u v * cRR G u v := by
    intro v
    rcases No7.ar01 (G := G) u v with h | h
    · rw [h]; ring
    · rw [h, q_def u v h]; ring
  have hd : ∑ v, ar G u v = 9 := h9 u
  simp only [redLoss, eH, pt, sum_sub_distrib, ← mul_sum, hd]; norm_num

theorem root_exists (hG : Valid G) (h9 : ∀ v, degR G v = 9) : ∃ u, redLoss G u = 3 := by
  by_contra hno
  simp only [not_exists] at hno
  have one : ∀ u, eH G u = 26 := by
    intro u
    have r := redLoss_eq h9 u
    have n1 := redLoss_nonneg hG u
    have n2 := blueLoss_nonneg hG u
    have s := rho_split (G := G) u
    have t := rho3 h9 u
    obtain ⟨E, hE⟩ := eH_even (G := G) u
    have := hno u
    omega
  have tot := sum_triples (tri G) tri_bac tri_acb tri_aac tri_abb tri_aba
  have hs : ∑ u, eH G u = ∑ u, ∑ v, ∑ w, tri G u v w := sum_congr rfl fun u _ => eH_eq u
  have h572 : ∑ u, eH G u = 572 := by simp [one]
  rw [hs, tot] at h572
  omega

section Root

variable (hG : Valid G) (h9 : ∀ v, degR G v = 9) (u : Fin 22) (hR : redLoss G u = 3)
include hG h9 hR

omit hG in
theorem blueLoss_zero : blueLoss G u = 0 := by
  have := rho_split (G := G) u; have := rho3 h9 u; linarith

theorem tight (w : Fin 22) (hw : ab G u w = 1) : tdef G u w = 0 := by
  have b0 := blueLoss_zero h9 u hR
  have all := (sum_eq_zero_iff_of_nonneg (fun v (_ : v ∈ univ) =>
    mul_nonneg (No7.ab_nonneg (G := G) u v) (tdef_nonneg' hG u v))).mp b0 w (mem_univ w)
  rw [hw, one_mul] at all
  exact all

theorem column4 (w : Fin 22) (hw : ab G u w = 1) : cRR G u w = 4 := by
  have hne : u ≠ w := by rintro rfl; simp [ab_self] at hw
  have hna : ¬ G.Adj u w := by intro a; simp [ab, ar, a, hne.symm] at hw
  have h := counts_blue (V := Fin Cell.N) G hne hna
  have t := tight hG h9 u hR w hw
  linarith [h.1, h.2.1, CB_eq, card_eq, h9 u, h9 w]

theorem star5 (w : Fin 22) (hw : ab G u w = 1) : No7.qT G u w = 5 := by
  have h := No7.qT_of_T (G := G) u w
  rw [hw, one_mul, one_mul, column4 hG h9 u hR w hw, h9 w] at h
  linarith

omit hG in

theorem eH24 : eH G u = 24 := by
  have := redLoss_eq h9 u; linarith

end Root

theorem card_T (h9 : ∀ v, degR G v = 9) (u : Fin 22) : ∑ x, ab G u x = 12 := by
  rw [No7.sum_ab, h9]; norm_num

theorem qT_eq (u i : Fin 22) : No7.qT G u i = degR G i - ar G u i - cRR G u i := by
  have h := sum_split (G := G) u (fun x => ar G x i)
  rw [sum_ar_eq_degR] at h
  have e : ∑ x, ar G u x * ar G x i = cRR G u i := by
    simp only [cRR]; exact sum_congr rfl fun x _ => by rw [ar_symm G x i]
  rw [e] at h
  simp only [No7.qT]; linarith

theorem c_eq (h9 : ∀ v, degR G v = 9) (u i : Fin 22) (hi : ar G u i = 1) : No7.qT G u i = 5 + tdef G u i := by
  have h := qT_eq (G := G) u i
  have q := q_def u i hi
  rw [hi, h9 i] at h
  linarith

theorem tdef_pair (h9 : ∀ v, degR G v = 9) {i j : Fin 22} (hij : i ≠ j) : tdef G i j = 4 - ar G i j - cRR G i j := by
  by_cases adj : G.Adj i j
  · have h := (counts_red (V := Fin Cell.N) G hij adj).1
    have ha : ar G i j = 1 := by simp [ar, adj]
    rw [ha]; linarith [CR_eq]
  · have h := counts_blue (V := Fin Cell.N) G hij adj
    have ha : ar G i j = 0 := by simp [ar, adj]
    rw [ha]; linarith [h.1, h.2.1, CB_eq, card_eq, h9 i, h9 j]

theorem cRR_split (u i j : Fin 22) : cRR G i j = ar G i u * ar G j u + cS G u i j + cT G u i j := by
  have h := sum_split (G := G) u (fun x => ar G i x * ar G j x)
  simp only [← mul_assoc] at h
  exact h

theorem eq1 (h9 : ∀ v, degR G v = 9) {u i j : Fin 22} (hi : ar G u i = 1) (hj : ar G u j = 1) (hij : i ≠ j) :
    cT G u i j = Bm G u i j - tdef G i j := by
  have s := cRR_split (G := G) u i j
  have t := tdef_pair h9 hij
  rw [ar_symm G i u, ar_symm G j u, hi, hj] at s
  simp only [Bm]; linarith

theorem cT_nonneg (u i j : Fin 22) : 0 ≤ cT G u i j :=
  sum_nonneg fun x _ => mul_nonneg (mul_nonneg (No7.ab_nonneg u x) (No7.ar_nonneg i x)) (No7.ar_nonneg j x)

theorem cT_self (u i : Fin 22) : cT G u i i = No7.qT G u i := by
  simp only [cT, No7.qT, mul_assoc, ar_sq]
  exact sum_congr rfl fun x _ => by rw [ar_symm G i x]

theorem triple_le (h9 : ∀ v, degR G v = 9) (u i j k : Fin 22) :
    No7.qT G u i + No7.qT G u j + No7.qT G u k - cT G u i j - cT G u i k - cT G u j k ≤ 12 := by
  have pt : ∀ x, ab G u x * ar G x i + ab G u x * ar G x j + ab G u x * ar G x k
      - ab G u x * ar G i x * ar G j x - ab G u x * ar G i x * ar G k x - ab G u x * ar G j x * ar G k x
      ≤ ab G u x := by
    intro x
    rw [ar_symm G x i, ar_symm G x j, ar_symm G x k]
    rcases No7.ab01 (G := G) u x with a | a <;> rcases No7.ar01 (G := G) i x with b | b <;>
      rcases No7.ar01 (G := G) j x with c | c <;> rcases No7.ar01 (G := G) k x with d | d <;>
      simp only [a, b, c, d] <;> norm_num
  have s := sum_le_sum fun x (_ : x ∈ univ) => pt x
  simp only [sum_add_distrib, sum_sub_distrib] at s
  rw [No7.sum_ab, h9] at s
  simp only [No7.qT, cT]; linarith

section Delta

variable (hG : Valid G) (h9 : ∀ v, degR G v = 9) (u : Fin 22) (hR : redLoss G u = 3)
include hG h9 hR

theorem colsum (i : Fin 22) (hi : ar G u i = 1) :
    ∑ j, ar G u j * (1 - if j = i then 1 else 0) * cT G u i j = 3 * No7.qT G u i := by
  have e0 : ∀ j, ar G u j * (1 - if j = i then (1 : ℤ) else 0) * cT G u i j
      = ar G u j * cT G u i j - (if j = i then ar G u j * cT G u i j else 0) := by
    intro j; split_ifs <;> ring
  have e1 : ∑ j, ar G u j * cT G u i j = ∑ x, ab G u x * ar G i x * cRR G u x := by
    calc ∑ j, ar G u j * cT G u i j
        = ∑ j, ∑ x, ar G u j * (ab G u x * ar G i x * ar G j x) := by simp only [cT, mul_sum]
      _ = ∑ x, ∑ j, ar G u j * (ab G u x * ar G i x * ar G j x) := sum_comm
      _ = ∑ x, ab G u x * ar G i x * cRR G u x := by
          refine sum_congr rfl fun x _ => ?_
          simp only [cRR, mul_sum]
          exact sum_congr rfl fun j _ => by rw [ar_symm G j x]; ring
  have e2 : ∑ x, ab G u x * ar G i x * cRR G u x = 4 * No7.qT G u i := by
    rw [No7.qT, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rcases No7.ab01 (G := G) u x with h | h
    · simp [h]
    · rw [h, column4 hG h9 u hR x h, ar_symm G i x]; ring
  have e3 : ∑ j, (if j = i then ar G u j * cT G u i j else 0) = No7.qT G u i := by
    rw [sum_ite_eq']; simp [hi, cT_self]
  rw [sum_congr rfl fun j _ => e0 j, sum_sub_distrib, e1, e2, e3]; ring

theorem delta_eq (i : Fin 22) (hi : ar G u i = 1) :
    delta G u i = ∑ j, ar G u j * (1 - if j = i then 1 else 0) * Bm G u i j - 3 * No7.qT G u i := by
  have pt : ∀ j, ar G u j * (1 - if j = i then 1 else 0) * Bm G u i j =
      ar G u j * (1 - if j = i then 1 else 0) * cT G u i j + ar G u j * tdef G i j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [tdef_self]
    · rcases No7.ar01 (G := G) u j with h | h
      · simp [h]
      · have := eq1 h9 hi h (Ne.symm hj)
        simp only [hj, ite_false, h]; linarith
  rw [sum_congr rfl fun j _ => pt j, sum_add_distrib, colsum hG h9 u hR i hi]
  simp only [delta]; ring

omit h9 hR in
theorem delta_nonneg (i : Fin 22) : 0 ≤ delta G u i :=
  sum_nonneg fun j _ => mul_nonneg (No7.ar_nonneg u j) (tdef_nonneg' hG i j)

omit hR in

theorem delta_le (i : Fin 22) : delta G u i ≤ 3 - tdef G u i := by
  have h := sum_split (G := G) u (fun v => tdef G i v)
  have r : rhoAct G i = 3 := rho3 h9 i
  rw [rhoAct] at r
  have n : 0 ≤ ∑ x, ab G u x * tdef G i x :=
    sum_nonneg fun x _ => mul_nonneg (No7.ab_nonneg u x) (tdef_nonneg' hG i x)
  have sy := tdef_symm (V := Fin Cell.N) G i u
  simp only [delta]; linarith

theorem delta_sum : ∑ i, ar G u i * delta G u i = 9 - ∑ i, ar G u i * tdef G u i ^ 2 := by
  have S1e := sum_tdef_S (G := G) u
  have hSe : ∀ x, hS G u x = cRR G u x := fun x => by
    simp only [hS, cRR]; exact sum_congr rfl fun y _ => mul_comm _ _
  have a1 : ∑ i, ar G u i * hS G u i = 24 := by
    simp only [hSe]; exact eH24 h9 u hR
  have a2 : ∑ i, ar G u i * degR G i = 81 := by
    simp only [h9]; rw [← sum_mul]; change degR G u * 9 = 81; rw [h9]; norm_num
  have a3 : ∑ j, ar G u j * hS G u j * degR G j = 216 := by
    simp only [h9]; rw [← sum_mul, a1]; norm_num
  have a4 : ∑ x, hS G u x ^ 2 = 273 + ∑ i, ar G u i * cRR G u i ^ 2 := by
    have h := sum_split (G := G) u (fun x => hS G u x ^ 2)
    rw [h, hS_self, h9]
    have t : ∑ x, ab G u x * hS G u x ^ 2 = 192 := by
      have : ∀ x, ab G u x * hS G u x ^ 2 = 16 * ab G u x := by
        intro x
        rcases No7.ab01 (G := G) u x with hx | hx
        · simp [hx]
        · rw [hx, hSe, column4 hG h9 u hR x hx]; norm_num
      rw [sum_congr rfl fun x _ => this x, ← mul_sum, No7.sum_ab, h9]; norm_num
    rw [t]; simp only [hSe]; ring
  have a5 : ∑ i, ar G u i * cRR G u i ^ 2 = 63 + ∑ i, ar G u i * tdef G u i ^ 2 := by
    have : ∀ i, ar G u i * cRR G u i ^ 2 =
        9 * ar G u i - 6 * (ar G u i * tdef G u i) + ar G u i * tdef G u i ^ 2 := by
      intro i
      rcases No7.ar01 (G := G) u i with hx | hx
      · simp [hx]
      · rw [hx, q_def u i hx]; ring
    have q3 : ∑ i, ar G u i * tdef G u i = 3 := hR
    have d9 : ∑ i, ar G u i = 9 := h9 u
    rw [sum_congr rfl fun i _ => this i]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, q3, d9]
    ring
  simp only [delta]
  rw [S1e, a1, a2, a3, a4, a5, h9 u]; ring

end Delta

theorem root_pen (hG : Valid G) (h : ∀ v, G.degree v = 9) :
    ∃ u, redLoss G u = 3 ∧ eH G u = 24 ∧ ∑ x, ab G u x = 12 ∧
      (∀ w, ab G u w = 1 → tdef G u w = 0 ∧ cRR G u w = 4 ∧ No7.qT G u w = 5) ∧
      (∑ i, ar G u i * tdef G u i = 3) ∧
      (∀ i, ar G u i = 1 → tdef G u i = 3 - cRR G u i ∧ No7.qT G u i = 5 + tdef G u i ∧
        0 ≤ delta G u i ∧ delta G u i ≤ 3 - tdef G u i ∧
        delta G u i = ∑ j, ar G u j * (1 - if j = i then 1 else 0) * Bm G u i j - 3 * No7.qT G u i) ∧
      (∀ i j, ar G u i = 1 → ar G u j = 1 → i ≠ j → cT G u i j = Bm G u i j - tdef G i j) ∧
      ∑ i, ar G u i * delta G u i = 9 - ∑ i, ar G u i * tdef G u i ^ 2 := by
  have h9 : ∀ v, degR G v = 9 := fun v => by rw [degree_card G v, h v]; norm_num
  obtain ⟨u, hR⟩ := root_exists hG h9
  refine ⟨u, hR, eH24 h9 u hR, card_T h9 u, fun w hw => ⟨tight hG h9 u hR w hw, column4 hG h9 u hR w hw,
    star5 hG h9 u hR w hw⟩, hR, fun i hi => ⟨q_def u i hi, c_eq h9 u i hi, delta_nonneg hG u i,
    delta_le hG h9 u i, delta_eq hG h9 u hR i hi⟩, fun i j hi hj hij => eq1 h9 hi hj hij,
    delta_sum hG h9 u hR⟩

end No9

end LeapsInBounds.Proofs.BookRamsey4722
