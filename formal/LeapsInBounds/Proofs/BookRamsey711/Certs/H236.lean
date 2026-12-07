module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 236: degrees 15:1,17:35,18:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert236 : Cert := .leaf [(.size 0, 1)]

theorem no236 : NoHist [0, 1, 0, 35, 1, 0, 0] := noHist_of_cert [0, 1, 0, 35, 1, 0, 0] (c := cert236) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
