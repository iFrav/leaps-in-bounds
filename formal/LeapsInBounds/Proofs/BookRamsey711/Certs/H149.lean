module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 149: degrees 16:2,17:30,18:4,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert149 : Cert := .leaf [(.size 3, 1)]

theorem no149 : NoHist [0, 0, 2, 30, 4, 0, 1] := noHist_of_cert [0, 0, 2, 30, 4, 0, 1] (c := cert149) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
