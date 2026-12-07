module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 68: degrees 17:36,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert068 : Cert := .leaf [(.size 1, 1)]

theorem no068 : NoHist [0, 0, 0, 36, 0, 0, 1] := noHist_of_cert [0, 0, 0, 36, 0, 0, 1] (c := cert068) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
