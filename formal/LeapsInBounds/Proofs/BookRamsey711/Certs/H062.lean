module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 62: degrees 17:34,19:2,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert062 : Cert := .leaf [(.size 2, 1)]

theorem no062 : NoHist [0, 0, 0, 34, 0, 2, 1] := noHist_of_cert [0, 0, 0, 34, 0, 2, 1] (c := cert062) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
