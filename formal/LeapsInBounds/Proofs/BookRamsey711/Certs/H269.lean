module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 269: degrees 14:1,17:32,18:4. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert269 : Cert := .leaf [(.size 0, 1)]

theorem no269 : NoHist [1, 0, 0, 32, 4, 0, 0] := noHist_of_cert [1, 0, 0, 32, 4, 0, 0] (c := cert269) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
