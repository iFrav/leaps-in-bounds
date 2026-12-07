module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 121: degrees 16:1,17:35,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert121 : Cert := .leaf [(.size 2, 1)]

theorem no121 : NoHist [0, 0, 1, 35, 0, 1, 0] := noHist_of_cert [0, 0, 1, 35, 0, 1, 0] (c := cert121) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
