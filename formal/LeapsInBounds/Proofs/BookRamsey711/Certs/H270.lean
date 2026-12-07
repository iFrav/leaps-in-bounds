module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 270: degrees 14:1,17:34,18:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert270 : Cert := .leaf [(.size 0, 1)]

theorem no270 : NoHist [1, 0, 0, 34, 2, 0, 0] := noHist_of_cert [1, 0, 0, 34, 2, 0, 0] (c := cert270) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
