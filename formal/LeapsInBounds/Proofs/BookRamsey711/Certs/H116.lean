module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 116: degrees 16:1,17:33,18:1,19:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert116 : Cert := .leaf [(.size 4, 1)]

theorem no116 : NoHist [0, 0, 1, 33, 1, 1, 1] := noHist_of_cert [0, 0, 1, 33, 1, 1, 1] (c := cert116) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
