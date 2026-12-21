module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.MaskBound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {I : Inst} {cfg : Cfg}

theorem sJ_nonneg (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) (k : ℤ) :
    0 ≤ ∑ p ∈ J.offDiag, I.B p.1 p.2 - 2 * k * ∑ a ∈ J, I.c a + 11 * k * (k + 1) := by
  have h := col4 hI hr J 0 k
  have h0 := prod_consec_nonneg ((zJ cfg J 0 : ℤ) - k)
  linarith

end LeapsInBounds.Proofs.BookRamsey4722.Ten
