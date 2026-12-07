module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 53: degrees 17:31,18:4,19:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert053 : Cert := .leaf [(.size 3, 1)]

theorem no053 : NoHist [0, 0, 0, 31, 4, 1, 1] := noHist_of_cert [0, 0, 0, 31, 4, 1, 1] (c := cert053) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
