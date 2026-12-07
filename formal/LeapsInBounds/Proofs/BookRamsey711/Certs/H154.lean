module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 154: degrees 16:2,17:32,18:2,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert154 : Cert := .leaf [(.size 3, 1)]

theorem no154 : NoHist [0, 0, 2, 32, 2, 0, 1] := noHist_of_cert [0, 0, 2, 32, 2, 0, 1] (c := cert154) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
