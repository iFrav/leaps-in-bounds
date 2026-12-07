module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 179: degrees 16:3,17:32,19:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert179 : Cert := (.leaf [(.wedge 0 1 0 1 0, 2), (.wedge 0 1 0 1 1, 2), (.wedge 0 1 1 1 0, 2), (.wedge 0 1 1 1 1, 2), (.wedge 0 2 0 1 0, -100), (.wedge 0 2 0 1 1, -100), (.wedge 0 2 1 1 0, 50), (.wedge 0 2 1 1 1, 50), (.wedge 2 0 0 1 0, 100), (.wedge 2 0 0 1 1, 100), (.wedge 2 0 1 1 0, -50), (.wedge 2 0 1 1 1, -50), (.triples 0 1 1, 2), (.ysym1 0 2 1 1 0 0, 50), (.ysym1 0 2 1 1 0 1, 50), (.ysym1 0 2 1 1 1 0, 50), (.ysym1 0 2 1 1 1 1, 50), (.ysym1 2 0 1 0 0 0, 100), (.ysym1 2 0 1 0 0 1, 100), (.ysym1 2 0 1 0 1 0, 100), (.ysym1 2 0 1 0 1 1, 100)])

theorem no179 : NoHist [0, 0, 3, 32, 0, 2, 0] := noHist_of_cert [0, 0, 3, 32, 0, 2, 0] (c := cert179) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
