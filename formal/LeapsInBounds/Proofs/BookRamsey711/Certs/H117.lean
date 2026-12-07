module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 117: degrees 16:1,17:33,18:2,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert117 : Cert := (.leaf [(.rho 3, 100), (.wedge 1 3 1 0 0, 100), (.wedge 1 3 1 1 0, -3), (.wedge 1 3 1 1 1, -3), (.wedge 1 3 1 2 1, 100), (.wedge 3 0 1 2 1, 33), (.wedge 3 1 1 0 1, -67), (.wedge 3 1 0 1 0, 2), (.wedge 3 1 0 1 1, 2), (.wedge 3 1 1 1 0, 5), (.wedge 3 1 1 1 1, 5), (.wedge 3 1 1 2 0, -63), (.wedge 3 2 0 2 1, 37), (.page 3 0 1 1 0, -33), (.page 3 0 1 1 1, 67), (.page 3 2 0 1 0, 63), (.page 3 2 0 1 1, -37), (.triples 3 1 1, 2), (.ysym1 1 3 0 1 0 1, 100), (.ysym1 1 3 2 1 1 0, 100), (.ysym2 3 0 1 1 1 1, 67), (.ysym2 3 1 0 1 1 0, 33), (.ysym1 3 1 1 1 0 0, 3), (.ysym1 3 1 1 1 0 1, 3), (.ysym1 3 1 1 1 1 0, 3), (.ysym1 3 1 1 1 1 1, 3), (.ysym2 3 1 2 1 0 1, 37), (.ysym2 3 2 1 0 1 0, 63)])

theorem no117 : NoHist [0, 0, 1, 33, 2, 1, 0] := noHist_of_cert [0, 0, 1, 33, 2, 1, 0] (c := cert117) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
