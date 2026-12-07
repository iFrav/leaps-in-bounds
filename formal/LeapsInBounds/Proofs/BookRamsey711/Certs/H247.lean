module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 247: degrees 15:1,16:1,17:32,18:2,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert247 : Cert := (.leaf [(.wedge 0 2 0 2 0, 3), (.wedge 0 2 0 2 1, 3), (.wedge 0 2 1 2 0, 3), (.wedge 0 2 1 2 1, 3), (.wedge 0 4 0 2 0, -100), (.wedge 0 4 0 2 1, -100), (.wedge 4 0 0 2 0, 100), (.wedge 4 0 0 2 1, 100), (.triples 0 2 2, 3), (.ysym1 4 0 2 0 0 0, 100), (.ysym1 4 0 2 0 0 1, 100), (.ysym1 4 0 2 0 1 0, 100), (.ysym1 4 0 2 0 1 1, 100)])

theorem no247 : NoHist [0, 1, 1, 32, 2, 1, 0] := noHist_of_cert [0, 1, 1, 32, 2, 1, 0] (c := cert247) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
