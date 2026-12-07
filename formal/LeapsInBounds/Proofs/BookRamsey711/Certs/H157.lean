module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 157: degrees 16:2,17:34,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert157 : Cert := .leaf [(.size 2, 1)]

theorem no157 : NoHist [0, 0, 2, 34, 0, 0, 1] := noHist_of_cert [0, 0, 2, 34, 0, 0, 1] (c := cert157) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
