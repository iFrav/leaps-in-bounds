module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsLow
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsTop

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

set_option exponentiation.threshold 30000 in
theorem lowBitStmt : LowBitStmt := by
  intro n hn h0 y
  obtain ⟨l, hl, _, hx, hrest⟩ := lowbit h0
  have hl2 : l < 2048 := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))] at hl
    exact Bool.false_ne_true hl
  rw [hx, lg_two_pow hl2, hrest]
  by_cases hyl : y = l
  · subst hyl; simp [hl]
  · simp [hyl]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
