module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 67: degrees 17:35,18:1,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert067 : Cert := .leaf [(.size 2, 1)]

theorem no067 : NoHist [0, 0, 0, 35, 1, 1, 0] := noHist_of_cert [0, 0, 0, 35, 1, 1, 0] (c := cert067) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
