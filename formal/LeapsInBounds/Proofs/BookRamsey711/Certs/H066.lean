module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 66: degrees 17:35,19:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert066 : Cert := .leaf [(.size 2, 1)]

theorem no066 : NoHist [0, 0, 0, 35, 0, 1, 1] := noHist_of_cert [0, 0, 0, 35, 0, 1, 1] (c := cert066) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
