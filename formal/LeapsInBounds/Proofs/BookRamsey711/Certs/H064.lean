module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 64: degrees 17:34,18:2,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert064 : Cert := .leaf [(.size 2, 1)]

theorem no064 : NoHist [0, 0, 0, 34, 2, 0, 1] := noHist_of_cert [0, 0, 0, 34, 2, 0, 1] (c := cert064) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
