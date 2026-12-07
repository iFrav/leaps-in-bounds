module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 50: degrees 17:30,18:6,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert050 : Cert := .leaf [(.size 2, 1)]

theorem no050 : NoHist [0, 0, 0, 30, 6, 0, 1] := noHist_of_cert [0, 0, 0, 30, 6, 0, 1] (c := cert050) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
