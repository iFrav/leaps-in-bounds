module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 113: degrees 16:1,17:32,18:3,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert113 : Cert := .leaf [(.size 3, 1)]

theorem no113 : NoHist [0, 0, 1, 32, 3, 0, 1] := noHist_of_cert [0, 0, 1, 32, 3, 0, 1] (c := cert113) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
