module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 271: degrees 14:1,17:36. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert271 : Cert := .leaf [(.size 0, 1)]

theorem no271 : NoHist [1, 0, 0, 36, 0, 0, 0] := noHist_of_cert [1, 0, 0, 36, 0, 0, 0] (c := cert271) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
