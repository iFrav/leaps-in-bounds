module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 251: degrees 15:1,16:1,17:35. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert251 : Cert := .leaf [(.size 0, 1)]

theorem no251 : NoHist [0, 1, 1, 35, 0, 0, 0] := noHist_of_cert [0, 1, 1, 35, 0, 0, 0] (c := cert251) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
