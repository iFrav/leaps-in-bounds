module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsConst
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem lg_all : (List.range 2048).all (fun l => lg (2 ^ l) == l) = true := by decide +kernel

theorem lg_two_pow {l : Nat} (hl : l < 2048) : lg (2 ^ l) = l := by
  have := List.all_eq_true.1 lg_all l (List.mem_range.2 hl); simpa using this

theorem low_split {n l : Nat} (hl : n.testBit l = true) (hlow : ∀ i < l, n.testBit i = false) :
    n = 2 ^ (l + 1) * (n / 2 ^ l / 2) + 2 ^ l ∧ n - 1 = 2 ^ (l + 1) * (n / 2 ^ l / 2) + (2 ^ l - 1) := by
  have hmod : n % 2 ^ l = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < l
    · simp [hi, hlow i hi]
    · simp [hi]
  have hm : (n / 2 ^ l).testBit 0 = true := by rw [Nat.testBit_div_two_pow, Nat.zero_add]; exact hl
  have hodd : n / 2 ^ l % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hm; simpa using hm
  have h1 : n = 2 ^ l * (n / 2 ^ l) := by
    have := Nat.div_add_mod n (2 ^ l); omega
  have h2 : n / 2 ^ l = 2 * (n / 2 ^ l / 2) + 1 := by have := Nat.div_add_mod (n / 2 ^ l) 2; omega
  have hp : 0 < 2 ^ l := Nat.two_pow_pos l
  have e : n = 2 ^ (l + 1) * (n / 2 ^ l / 2) + 2 ^ l := by
    conv_lhs => rw [h1, h2]
    rw [Nat.pow_succ]; ring
  refine ⟨e, ?_⟩
  omega

theorem lowbit {n : Nat} (hn : n ≠ 0) : ∃ l, n.testBit l = true ∧ (∀ i < l, n.testBit i = false) ∧
    n ^^^ (n &&& (n - 1)) = 2 ^ l ∧ ∀ i, (n &&& (n - 1)).testBit i = (n.testBit i && !decide (i = l)) := by
  have hex : ∃ i, n.testBit i = true := Nat.exists_testBit_of_ne_zero hn
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_, ?_⟩
  · have := Nat.find_min hex hi; simpa using this
  have hlow : ∀ i < Nat.find hex, n.testBit i = false := fun i hi => by
    have := Nat.find_min hex hi; simpa using this
  obtain ⟨e1, e2⟩ := low_split (Nat.find_spec hex) hlow
  set l := Nat.find hex
  set a := n / 2 ^ l / 2
  have hb1 : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hb2 : 2 ^ l - 1 < 2 ^ (l + 1) := by omega
  have bits : ∀ i, (n &&& (n - 1)).testBit i = (n.testBit i && !decide (i = l)) := by
    intro i
    rw [Nat.testBit_and, e2]
    conv_lhs => rw [e1]
    rw [Nat.testBit_two_pow_mul_add _ hb1, Nat.testBit_two_pow_mul_add _ hb2]
    conv_rhs => rw [e1, Nat.testBit_two_pow_mul_add _ hb1]
    by_cases hi : i < l + 1
    · simp only [hi, ite_true, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hil : i = l <;> simp [hil] ; omega
    · simp only [hi, ite_false]
      have : ¬ i = l := by omega
      simp [this]
  refine ⟨?_, bits⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, bits, Nat.testBit_two_pow]
  by_cases hil : i = l
  · have hl' : n.testBit l = true := Nat.find_spec hex
    rw [hil]; simp [hl']
  · have : ¬ l = i := fun h => hil h.symm
    simp [hil, this]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
