module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsGuard

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

def blkOf (k N j : Nat) : Nat := (N >>> (k * j)) % 2 ^ k

theorem blkOf_lt (k N j : Nat) : blkOf k N j < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)

theorem blkOf_testBit (k N j t : Nat) : (blkOf k N j).testBit t = (decide (t < k) && N.testBit (k * j + t)) := by
  rw [blkOf, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem pk_of_bits {k n N : Nat} (hk : 0 < k) (hN : N < 2 ^ (k * n)) : N = pk k n (blkOf k N) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k * n
  · obtain ⟨he, hw, hj⟩ := pos_split hk hi
    rw [he, testBit_pk (fun w _ => blkOf_lt k N w) hw hj, blkOf_testBit]; simp [hj]
  · rw [testBit_pk_high (fun w _ => blkOf_lt k N w) (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega)))

theorem pos2049 {j t : Nat} (ht : t < 2049) : (2049 * j + t) / 2049 = j ∧ (2049 * j + t) % 2049 = t := by
  constructor <;> omega

set_option exponentiation.threshold 30000 in

theorem guard_sem {R L G : Nat} (u : Nat → Bool)
    (hR : ∀ p, R.testBit p = true → p < 20490 ∧ p % 2049 < 2048 ∧ u (p / 2049) = true)
    (hL : ∀ p, L.testBit p = (decide (p < 20490 ∧ p % 2049 < 2048) && u (p / 2049)))
    (hG : ∀ p, G.testBit p = (decide (p < 20490 ∧ p % 2049 = 2048) && u (p / 2049))) :
    Nat.beq ((R + L) &&& G) G = true ↔ ∀ j < 10, u j = true → ∃ y < 2048, R.testBit (2049 * j + y) = true := by
  have hRb : R < 2 ^ (2049 * 10) := Nat.lt_pow_two_of_testBit _ fun i hi => by
    cases h : R.testBit i
    · rfl
    · exact absurd (hR i h).1 (by omega)
  have hLb : L < 2 ^ (2049 * 10) := Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [hL]; simp [-Nat.reducePow]; omega
  have hGb : G < 2 ^ (2049 * 10) := Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [hG]; simp [-Nat.reducePow]; omega
  have eL : ∀ j < 10, blkOf 2049 L j = if u j then 2 ^ 2048 - 1 else 0 := by
    intro j hj
    apply Nat.eq_of_testBit_eq; intro t
    rw [blkOf_testBit, hL]
    by_cases ht : t < 2049
    · have e1 : (2049 * j + t) / 2049 = j := by omega
      have e2 : (2049 * j + t) % 2049 = t := by omega
      have e3 : 2049 * j + t < 20490 := by omega
      rw [e1, e2]
      cases hu : u j <;> simp [-Nat.reducePow, e3, ht, Nat.testBit_two_pow_sub_one]
    · have h2 : ¬ t < 2048 := by omega
      cases u j <;> simp [-Nat.reducePow, ht, h2, Nat.testBit_two_pow_sub_one]
  have eG : ∀ j < 10, blkOf 2049 G j = if u j then 2 ^ 2048 else 0 := by
    intro j hj
    apply Nat.eq_of_testBit_eq; intro t
    rw [blkOf_testBit, hG]
    by_cases ht : t < 2049
    · have e1 : (2049 * j + t) / 2049 = j := by omega
      have e2 : (2049 * j + t) % 2049 = t := by omega
      have e3 : 2049 * j + t < 20490 := by omega
      rw [e1, e2]
      cases hu : u j
      · simp [-Nat.reducePow]
      · by_cases h4 : t = 2048
        · subst h4; simp [-Nat.reducePow, e3]
        · have : ¬ 2048 = t := fun h => h4 h.symm
          simp [-Nat.reducePow, h4, this]
    · have h2 : ¬ 2048 = t := by omega
      cases u j <;> simp [-Nat.reducePow, ht, h2]
  have eR : ∀ j < 10, blkOf 2049 R j < 2 ^ 2048 := by
    intro j hj
    apply Nat.lt_pow_two_of_testBit; intro t ht
    rw [blkOf_testBit]
    by_cases ht' : t < 2049
    · cases h : R.testBit (2049 * j + t)
      · simp [-Nat.reducePow]
      · have h5 := hR _ h
        have e2 : (2049 * j + t) % 2049 = t := by omega
        rw [e2] at h5; omega
    · simp [-Nat.reducePow, ht']
  have hs : ∀ j < 10, blkOf 2049 R j + blkOf 2049 L j < 2 ^ 2049 := by
    intro j hj
    have := eR j hj; rw [eL j hj]; split <;> rw [Nat.pow_succ] <;> omega
  have hlhs : Nat.beq ((R + L) &&& G) G = true ↔
      ∀ j < 10, (blkOf 2049 R j + blkOf 2049 L j) &&& blkOf 2049 G j = blkOf 2049 G j := by
    conv_lhs => rw [pk_of_bits (by omega) hRb, pk_of_bits (by omega) hLb, pk_of_bits (by omega) hGb]
    rw [pk_add, pk_and (by omega) hs (fun j _ => blkOf_lt 2049 G j), Nat.beq_eq]
    exact pk_ext (fun j hj => lt_of_le_of_lt Nat.and_le_left (hs j hj)) (fun j _ => blkOf_lt 2049 G j)
  rw [hlhs]
  have hne : ∀ j < 10, (0 < blkOf 2049 R j ↔ ∃ y < 2048, R.testBit (2049 * j + y) = true) := by
    intro j hj
    constructor
    · intro hpos
      obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero (show blkOf 2049 R j ≠ 0 by omega)
      rw [blkOf_testBit] at ht
      simp only [-Nat.reducePow, Bool.and_eq_true, decide_eq_true_eq] at ht
      have h5 := hR _ ht.2
      have e2 : (2049 * j + t) % 2049 = t := by omega
      rw [e2] at h5
      exact ⟨t, h5.2.1, ht.2⟩
    · rintro ⟨y, hy, hb⟩
      apply Nat.pos_of_ne_zero; intro h0
      have := blkOf_testBit 2049 R j y
      rw [h0, Nat.zero_testBit, hb] at this
      simp [-Nat.reducePow] at this; omega
  constructor
  · intro h j hj hu
    have := h j hj
    rw [eL j hj, eG j hj, hu, ite_eq_left rfl, ite_eq_left rfl, guard_block (eR j hj)] at this
    apply (hne j hj).1
    by_contra hc
    rw [ite_eq_right hc] at this
    exact absurd this.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
  · intro h j hj
    rw [eL j hj, eG j hj]
    cases hu : u j
    · simp [-Nat.reducePow]
    · simp only [-Nat.reducePow, ite_true]
      rw [guard_block (eR j hj), ite_eq_left ((hne j hj).2 (h j hj hu))]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
