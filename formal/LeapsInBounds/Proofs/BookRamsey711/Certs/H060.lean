module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 60: degrees 17:33,18:2,19:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert060 : Cert := .leaf [(.size 3, 1)]

theorem no060 : NoHist [0, 0, 0, 33, 2, 1, 1] := noHist_of_cert [0, 0, 0, 33, 2, 1, 1] (c := cert060) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
