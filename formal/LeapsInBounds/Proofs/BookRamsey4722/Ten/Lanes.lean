module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Lanes

open Finset

def LB : ℕ := 65536

def pk (v : ℕ → ℕ) (n : ℕ) : ℕ := ∑ l ∈ range n, v l * LB ^ l

theorem pk_succ (v : ℕ → ℕ) (n : ℕ) : pk v (n + 1) = pk v n + v n * LB ^ n := by
  simp [pk, sum_range_succ]

theorem pk_add (v w : ℕ → ℕ) (n : ℕ) : pk v n + pk w n = pk (fun l => v l + w l) n := by
  simp [pk, ← sum_add_distrib, add_mul]

theorem pk_smul (c : ℕ) (v : ℕ → ℕ) (n : ℕ) : c * pk v n = pk (fun l => c * v l) n := by
  simp only [pk, Finset.mul_sum, mul_assoc]

theorem pk_sub (v w : ℕ → ℕ) (n : ℕ) (h : ∀ l < n, w l ≤ v l) : pk v n - pk w n = pk (fun l => v l - w l) n := by
  have : pk (fun l => v l - w l) n + pk w n = pk v n := by
    rw [pk_add]; unfold pk
    exact sum_congr rfl fun l hl => by
      show (v l - w l + w l) * _ = _
      rw [Nat.sub_add_cancel (h l (mem_range.1 hl))]
  omega

theorem pk_lt (v : ℕ → ℕ) (n : ℕ) (h : ∀ l < n, v l < LB) : pk v n < LB ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, pow_succ]
    have h1 := ih fun l hl => h l (by omega)
    have h2 : v n ≤ LB - 1 := by have := h n (by omega); omega
    have h3 : v n * LB ^ n ≤ (LB - 1) * LB ^ n := Nat.mul_le_mul_right _ h2
    have h4 : (LB - 1) * LB ^ n + LB ^ n = LB ^ n * LB := by
      rw [← Nat.succ_mul, mul_comm]; rfl
    omega

theorem pk_lane (v : ℕ → ℕ) (n : ℕ) (h : ∀ l < n, v l < LB) {l : ℕ} (hl : l < n) :
    (pk v n / LB ^ l) % LB = v l := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pk_succ]
    rcases Nat.lt_or_ge l n with hl' | hl'
    · have hpow : LB ^ n = LB ^ l * (LB * LB ^ (n - l - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hp : 0 < LB ^ l := Nat.pow_pos (by decide)
      rw [hpow, ← mul_assoc, mul_comm (v n), mul_assoc, Nat.add_mul_div_left _ _ hp, Nat.mul_left_comm,
        Nat.add_mul_mod_self_left]
      exact ih (fun l hl => h l (by omega)) hl'
    · have hle : l = n := by omega
      subst hle
      have hlt := pk_lt v l (fun l' hl' => h l' (by omega))
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (h l (by omega))

theorem LB_pow (l : ℕ) : LB ^ l = 2 ^ (16 * l) := by rw [pow_mul]; rfl

theorem testBit_lane (x l : ℕ) : x.testBit (16 * l + 15) = ((x / LB ^ l) % LB).testBit 15 := by
  rw [LB_pow, show LB = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

theorem testBit15 {v : ℕ} (hv : v < LB) : v.testBit 15 = decide (32768 ≤ v) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold LB at hv
  have : v / 2 ^ 15 % 2 = 1 ↔ 32768 ≤ v := by constructor <;> intro h <;> omega
  simp only [this]

theorem pk_bit (v : ℕ → ℕ) (n : ℕ) (h : ∀ l < n, v l < LB) {l : ℕ} (hl : l < n) :
    (pk v n).testBit (16 * l + 15) = decide (32768 ≤ v l) := by
  rw [testBit_lane, pk_lane v n h hl, testBit15 (h l hl)]

theorem pk_congr {v w : ℕ → ℕ} {n : ℕ} (h : ∀ l < n, v l = w l) : pk v n = pk w n :=
  sum_congr rfl fun l hl => by rw [h l (mem_range.1 hl)]

theorem pk_append (v : ℕ → ℕ) (m n : ℕ) : pk v (m + n) = pk v m + LB ^ m * pk (fun l => v (m + l)) n := by
  unfold pk
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by rw [pow_add]; ring

def ONES (m : ℕ) : ℕ := (LB ^ m - 1) / (LB - 1)

theorem ones_mul (m : ℕ) : (LB - 1) * pk (fun _ => 1) m + 1 = LB ^ m := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    rw [pk_succ, mul_add, pow_succ]
    have : LB ^ m * LB = (LB - 1) * LB ^ m + LB ^ m := by rw [← Nat.succ_mul, mul_comm]; rfl
    rw [this, ← ih]; ring

theorem ones_eq (m : ℕ) : ONES m = pk (fun _ => 1) m := by
  unfold ONES
  rw [← ones_mul m, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

def rep3 (x m : ℕ) : ℕ := x + LB ^ m * x + LB ^ (2 * m) * x

def dl : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => if i < k then rep3 (dl k i) (3 ^ k) else
      if i = k then LB ^ (3 ^ k) * ONES (3 ^ k) + LB ^ (2 * 3 ^ k) * (2 * ONES (3 ^ k)) else 0

theorem pk_three (v : ℕ → ℕ) (m : ℕ) : pk v (3 * m) =
    pk v m + LB ^ m * pk (fun l => v (m + l)) m + LB ^ (2 * m) * pk (fun l => v (2 * m + l)) m := by
  rw [show 3 * m = (m + m) + m by ring, pk_append, pk_append, two_mul]

theorem dl_eq {i k : ℕ} (hik : i < k) : dl k i = pk (fun l => l / 3 ^ i % 3) (3 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [dl, pow_succ, mul_comm (3 ^ k) 3, pk_three]
    by_cases h : i < k
    · simp only [h, ↓reduceIte]
      rw [ih h, rep3]
      have hd : ∀ c, c < 3 → ∀ l, (c * 3 ^ k + l) / 3 ^ i % 3 = l / 3 ^ i % 3 := by
        intro c _ l
        have : 3 ^ k = 3 ^ i * (3 * 3 ^ (k - i - 1)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [this, show c * (3 ^ i * (3 * 3 ^ (k - i - 1))) + l = l + 3 ^ i * (c * 3 * 3 ^ (k - i - 1)) by ring,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), show c * 3 * 3 ^ (k - i - 1) = 3 * (c * 3 ^ (k - i - 1)) by ring,
          Nat.add_mul_mod_self_left]
      rw [pk_congr (v := fun l => (3 ^ k + l) / 3 ^ i % 3) (w := fun l => l / 3 ^ i % 3)
          (fun l _ => by simpa using hd 1 (by decide) l),
        pk_congr (v := fun l => (2 * 3 ^ k + l) / 3 ^ i % 3) (w := fun l => l / 3 ^ i % 3)
          (fun l _ => hd 2 (by decide) l)]
    · have hi : i = k := by omega
      subst hi
      simp only [lt_irrefl, ↓reduceIte]
      rw [ones_eq]
      have h0 : pk (fun l => l / 3 ^ i % 3) (3 ^ i) = 0 := by
        rw [pk_congr (w := fun _ => 0) (fun l hl => by rw [Nat.div_eq_of_lt hl])]
        simp [pk]
      have h1 : pk (fun l => (3 ^ i + l) / 3 ^ i % 3) (3 ^ i) = pk (fun _ => 1) (3 ^ i) :=
        pk_congr fun l hl => by rw [Nat.add_comm, Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hl]
      have h2 : pk (fun l => (2 * 3 ^ i + l) / 3 ^ i % 3) (3 ^ i) = 2 * pk (fun _ => 1) (3 ^ i) := by
        rw [pk_smul]
        exact pk_congr fun l hl => by
          rw [show 2 * 3 ^ i + l = l + 3 ^ i * 2 by ring, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hl]
      rw [h0, h1, h2]; ring

def spread : ℕ → ℕ → ℕ
  | 0, x => if x % 2 = 1 then 32768 else 0
  | k + 1, x => bif Nat.beq x 0 then 0 else spread k (x % 2 ^ (2 ^ k)) + LB ^ (2 ^ k) * spread k (x / 2 ^ (2 ^ k))

theorem spread_eq (k x : ℕ) : spread k x = pk (fun l => 32768 * (x.testBit l).toNat) (2 ^ k) := by
  induction k generalizing x with
  | zero =>
    simp only [spread, pow_zero, pk, range_one, sum_singleton, mul_one]
    rw [Nat.testBit_zero]
    by_cases h : x % 2 = 1 <;> simp [h]
  | succ k ih =>
    rw [spread]
    cases hx : Nat.beq x 0
    · simp only [Bool.cond_false]
      rw [ih, ih, pow_succ, mul_two, pk_append]
      congr 1
      · exact pk_congr fun l hl => by rw [Nat.testBit_mod_two_pow]; simp [hl]
      · congr 1
        exact pk_congr fun l _ => by rw [Nat.testBit_div_two_pow, Nat.add_comm l]
    · rw [Nat.beq_eq] at hx; subst hx
      simp only [Bool.cond_true, Nat.zero_testBit, Bool.toNat_false, mul_zero]
      simp [pk]

theorem spread_bit (k x : ℕ) {l : ℕ} (hl : l < 2 ^ k) : (spread k x).testBit (16 * l + 15) = x.testBit l := by
  rw [spread_eq, pk_bit _ _ (fun l _ => by cases x.testBit l <;> simp [LB]) hl]
  cases x.testBit l <;> simp

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Lanes
