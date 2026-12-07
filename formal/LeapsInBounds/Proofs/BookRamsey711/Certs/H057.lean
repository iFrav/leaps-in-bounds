module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 57: degrees 17:32,18:4,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert057 : Cert := .leaf [(.size 2, 1)]

theorem no057 : NoHist [0, 0, 0, 32, 4, 0, 1] := noHist_of_cert [0, 0, 0, 32, 4, 0, 1] (c := cert057) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
