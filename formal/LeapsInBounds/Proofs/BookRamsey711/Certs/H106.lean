module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 106: degrees 16:1,17:30,18:5,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert106 : Cert := .leaf [(.size 3, 1)]

theorem no106 : NoHist [0, 0, 1, 30, 5, 0, 1] := noHist_of_cert [0, 0, 1, 30, 5, 0, 1] (c := cert106) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
