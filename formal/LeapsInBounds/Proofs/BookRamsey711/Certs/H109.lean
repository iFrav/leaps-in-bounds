module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 109: degrees 16:1,17:31,18:3,19:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert109 : Cert := .leaf [(.size 4, 1)]

theorem no109 : NoHist [0, 0, 1, 31, 3, 1, 1] := noHist_of_cert [0, 0, 1, 31, 3, 1, 1] (c := cert109) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
