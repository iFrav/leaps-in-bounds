module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 235: degrees 15:1,17:35,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert235 : Cert := .leaf [(.size 2, 1)]

theorem no235 : NoHist [0, 1, 0, 35, 0, 0, 1] := noHist_of_cert [0, 1, 0, 35, 0, 0, 1] (c := cert235) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
