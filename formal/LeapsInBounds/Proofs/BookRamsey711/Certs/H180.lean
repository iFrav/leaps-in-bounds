module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 180: degrees 16:3,17:32,18:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert180 : Cert := .leaf [(.size 3, 1)]

theorem no180 : NoHist [0, 0, 3, 32, 1, 0, 1] := noHist_of_cert [0, 0, 3, 32, 1, 0, 1] (c := cert180) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
