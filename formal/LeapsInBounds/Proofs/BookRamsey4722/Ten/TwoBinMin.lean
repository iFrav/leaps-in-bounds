module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

def TwoBinMinStmt : Prop :=
  ∀ r W Ls y' : Nat, 4 ≤ r → r ≤ 10 → y' ≤ Ls → y' ≤ W → (r = 10 → y' = W) →
    Gn r (min (r * W / 10) Ls) + Gn (10 - r) (W - min (r * W / 10) Ls) ≤ Gn r y' + Gn (10 - r) (W - y')

namespace TwoBin

def D2 (n t : ℤ) : ℤ := 2 * (t / n) * t - n * ((t / n) * (t / n + 1))

theorem D2_succ {n : ℤ} (hn : 0 < n) (t : ℤ) : D2 n (t + 1) = D2 n t + 2 * (t / n) := by
  unfold D2
  have hd := Int.mul_ediv_add_emod t n
  have h0 := Int.emod_nonneg t (ne_of_gt hn)
  have h1 := Int.emod_lt_of_pos t hn
  set q := t / n
  set s := t % n
  rcases lt_or_eq_of_le (show s + 1 ≤ n by omega) with hl | he
  · have : (t + 1) / n = q := by
      rw [show t + 1 = (s + 1) + n * q by linarith, Int.add_mul_ediv_left _ _ (ne_of_gt hn),
        Int.ediv_eq_zero_of_lt (by omega) hl, zero_add]
    rw [this]; ring
  · have : (t + 1) / n = q + 1 := by
      rw [show t + 1 = n * (q + 1) by rw [← he] at hd ⊢; linarith, Int.mul_ediv_cancel_left _ (ne_of_gt hn)]
    rw [this]
    have : t = n * q + n - 1 := by linarith
    rw [this]; ring

def F (r m W y : ℤ) : ℤ := D2 r y + D2 m (W - y)

theorem F_succ {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W y : ℤ) :
    F r m W (y + 1) = F r m W y + 2 * (y / r) - 2 * ((W - y - 1) / m) := by
  unfold F
  rw [D2_succ hr]
  have := D2_succ hm (W - y - 1)
  rw [show W - y - 1 + 1 = W - y by ring] at this
  rw [show W - (y + 1) = W - y - 1 by ring]
  linarith

theorem step_down {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W a : ℤ) (h : (r + m) * (a + 1) ≤ r * W) :
    F r m W (a + 1) ≤ F r m W a := by
  rw [F_succ hr hm]
  have hd := Int.mul_ediv_add_emod a r
  have h0 := Int.emod_nonneg a (ne_of_gt hr)
  have h1 := Int.emod_lt_of_pos a hr
  set q := a / r
  set s := a % r
  have key : q * m ≤ W - a - 1 := by nlinarith
  have := Int.le_ediv_of_mul_le hm key
  linarith

theorem step_up {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W a : ℤ) (h : r * W < (r + m) * (a + 1)) :
    F r m W a ≤ F r m W (a + 1) := by
  rw [F_succ hr hm]
  have hd := Int.mul_ediv_add_emod a r
  have h0 := Int.emod_nonneg a (ne_of_gt hr)
  have h1 := Int.emod_lt_of_pos a hr
  set q := a / r
  set s := a % r
  have key : W - a - 1 < (q + 1) * m := by nlinarith [mul_nonneg (le_of_lt hm) (show (0:ℤ) ≤ r - 1 - s by omega)]
  have := Int.ediv_lt_of_lt_mul hm key
  linarith

theorem down {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W a : ℤ) :
    ∀ k : ℕ, a + k ≤ r * W / (r + m) → F r m W (a + k) ≤ F r m W a := by
  have hn : 0 < r + m := by omega
  have hy := Int.ediv_mul_le (r * W) (ne_of_gt hn)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : a + k ≤ r * W / (r + m) := by push_cast at hk; omega
    have step := step_down hr hm W (a + k) (by push_cast at hk; nlinarith)
    have := ih hk'
    push_cast
    rw [← add_assoc]
    linarith

theorem up {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W a : ℤ) (ha : r * W / (r + m) ≤ a) :
    ∀ k : ℕ, F r m W a ≤ F r m W (a + k) := by
  have hn : 0 < r + m := by omega
  have hy := Int.lt_ediv_add_one_mul_self (r * W) hn
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have step := step_up hr hm W (a + k) (by nlinarith)
    push_cast
    rw [← add_assoc]
    linarith

theorem min_free {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W y : ℤ) :
    F r m W (r * W / (r + m)) ≤ F r m W y := by
  rcases le_total y (r * W / (r + m)) with h | h
  · have := down hr hm W y (r * W / (r + m) - y).toNat (by omega)
    rwa [show y + ((r * W / (r + m) - y).toNat : ℤ) = r * W / (r + m) by omega] at this
  · have := up hr hm W (r * W / (r + m)) le_rfl (y - r * W / (r + m)).toNat
    rwa [show r * W / (r + m) + ((y - r * W / (r + m)).toNat : ℤ) = y by omega] at this

theorem min_capped {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (W L y : ℤ) (hy : y ≤ L) :
    F r m W (min (r * W / (r + m)) L) ≤ F r m W y := by
  rcases le_total (r * W / (r + m)) L with h | h
  · rw [min_eq_left h]; exact min_free hr hm W y
  · rw [min_eq_right h]
    have := down hr hm W y (L - y).toNat (by omega)
    rwa [show y + ((L - y).toNat : ℤ) = L by omega] at this

end TwoBin

open TwoBin in

theorem two_Gn {n : Nat} (hn : 0 < n) (t : Nat) : 2 * (Gn n t : ℤ) = D2 n t := by
  have hb : Nat.beq n 0 = false := by cases n with | zero => omega | succ n => rfl
  unfold Gn D2
  simp only [hb, Bool.cond_false]
  change 2 * ((t / n * t - n * (t / n * (t / n + 1)) / 2 : Nat) : ℤ) = _
  have hk : ((t / n : Nat) : ℤ) = (t : ℤ) / (n : ℤ) := Int.natCast_ediv t n
  rw [← hk]
  have hle := Nat.div_mul_le_self t n
  generalize t / n = k at hle ⊢
  have hev : (n * (k * (k + 1))) % 2 = 0 := by
    have := Nat.even_iff.mp (Nat.even_mul_succ_self k)
    rw [Nat.mul_mod, this, Nat.mul_zero, Nat.zero_mod]
  have hX : n * (k * (k + 1)) ≤ 2 * (k * t) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp
    · have h1 : k * (k * n) ≤ k * t := Nat.mul_le_mul_left k hle
      have h2 : n * k ≤ n * k * k := Nat.le_mul_of_pos_right _ h0
      nlinarith
  have hd : 2 * (n * (k * (k + 1)) / 2) = n * (k * (k + 1)) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
  have hle2 : n * (k * (k + 1)) / 2 ≤ k * t := Nat.div_le_of_le_mul hX
  rw [Nat.cast_sub hle2]
  have hdz : (2 : ℤ) * ((n * (k * (k + 1)) / 2 : Nat) : ℤ) = ((n * (k * (k + 1)) : Nat) : ℤ) := by exact_mod_cast hd
  push_cast at hdz ⊢
  linarith

open TwoBin in
theorem twoBinMin : TwoBinMinStmt := by
  intro r W Ls y' hr4 hr10 hyL hyW h10
  have hyW' : min (r * W / 10) Ls ≤ W :=
    le_trans (min_le_left _ _) (Nat.div_le_of_le_mul (by nlinarith))
  rcases Nat.lt_or_ge r 10 with hr | hr
  ·
    have hm : 0 < 10 - r := by omega
    suffices h : 2 * ((Gn r (min (r * W / 10) Ls) : ℤ) + Gn (10 - r) (W - min (r * W / 10) Ls)) ≤
        2 * ((Gn r y' : ℤ) + Gn (10 - r) (W - y')) by
      have h' : (Gn r (min (r * W / 10) Ls) : ℤ) + Gn (10 - r) (W - min (r * W / 10) Ls) ≤
          (Gn r y' : ℤ) + Gn (10 - r) (W - y') := by linarith
      exact_mod_cast h'
    rw [mul_add, mul_add, two_Gn (by omega), two_Gn hm, two_Gn (by omega), two_Gn hm,
      Nat.cast_sub hyW', Nat.cast_sub hyW]
    have key := min_capped (r := (r : ℤ)) (m := ((10 - r : Nat) : ℤ)) (by exact_mod_cast (by omega : 0 < r))
      (by exact_mod_cast hm) (W : ℤ) (Ls : ℤ) (y' : ℤ) (by exact_mod_cast hyL)
    have h10' : ((r : ℤ) + ((10 - r : Nat) : ℤ)) = 10 := by push_cast [Nat.cast_sub (le_of_lt hr)]; ring
    rw [h10'] at key
    have hmin : ((min (r * W / 10) Ls : Nat) : ℤ) = min ((r : ℤ) * W / 10) (Ls : ℤ) := by push_cast; rfl
    unfold F at key
    rw [hmin]
    exact key
  ·
    have hr' : r = 10 := by omega
    have hy := h10 hr'
    subst hr'; subst hy
    have : min (10 * y' / 10) Ls = y' := by omega
    rw [this]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
