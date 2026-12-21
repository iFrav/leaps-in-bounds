module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsCands

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

theorem testBit_geP (L : Nat) (q : Pl) (m0 m1 m2 m3 k b : Nat) (hL : L.testBit b = true) (hk : k < 16)
    (h0 : m0.testBit b = k.testBit 0) (h1 : m1.testBit b = k.testBit 1) (h2 : m2.testBit b = k.testBit 2)
    (h3 : m3.testBit b = k.testBit 3) :
    (geP L q m0 m1 m2 m3).testBit b = decide (k ≤ pv q b) := by
  rw [← testBit_ge L q k b hL]
  have hb : Nat.ble 16 k = false := by
    rcases h : Nat.ble 16 k
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
  simp only [geP, ge, hb, Bool.cond_false, bit_eq, land_eq, lor_eq, xor_eq]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hL, h0, h1, h2, h3]
  generalize k.testBit 0 = a0
  generalize k.testBit 1 = a1
  generalize k.testBit 2 = a2
  generalize k.testBit 3 = a3
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  · simp only [Bool.cond_true, Bool.cond_false, Nat.testBit_and, Nat.testBit_or, hL]
    cases q.c0.testBit b <;> cases q.c1.testBit b <;> cases q.c2.testBit b <;> cases q.c3.testBit b <;> rfl

theorem testBit_geP_out (L : Nat) (q : Pl) (m0 m1 m2 m3 b : Nat) (hL : L.testBit b = false)
    (h0 : m0.testBit b = false) (h1 : m1.testBit b = false) (h2 : m2.testBit b = false)
    (h3 : m3.testBit b = false) :
    (geP L q m0 m1 m2 m3).testBit b = false := by
  simp only [geP, land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hL, h0, h1, h2, h3]
  cases q.c0.testBit b <;> cases q.c1.testBit b <;> cases q.c2.testBit b <;> cases q.c3.testBit b <;> rfl

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
