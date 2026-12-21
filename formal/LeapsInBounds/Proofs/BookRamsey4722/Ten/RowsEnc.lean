module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsIN
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsTop

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

def uOf (s : State) (j : Nat) : Bool := !decide (∃ h : j < 10, (⟨j, h⟩ : Fin 10) ∈ s.P)

def xOf (s : State) (i : Nat) : Nat := if h : i < 10 then mskF (s.X ⟨i, h⟩) else 0

def EncB (LO HI okm : Nat) (c : Nat → Nat) (st : St) (s : State) : Prop :=
  LOK (uOf s) st.L ∧ GOK (uOf s) st.G ∧ PmOK (uOf s) st.Pm ∧ XPOK (uOf s) (xOf s) st.XP ∧
  DpOK LO HI c (uOf s) (xOf s) st.Dp ∧ BrkOK (uOf s) (xOf s) st.brk ∧ KOK okm (uOf s) (xOf s) st.K ∧
  INB (uOf s) (xOf s) st.IN ∧ COK (uOf s) (xOf s) st.C

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
