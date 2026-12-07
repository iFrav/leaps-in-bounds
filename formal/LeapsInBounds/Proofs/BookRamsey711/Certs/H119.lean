module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 119: degrees 16:1,17:34,18:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert119 : Cert := .leaf [(.size 3, 1)]

theorem no119 : NoHist [0, 0, 1, 34, 1, 0, 1] := noHist_of_cert [0, 0, 1, 34, 1, 0, 1] (c := cert119) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
