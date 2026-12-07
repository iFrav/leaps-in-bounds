module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 101: degrees 16:1,17:28,18:7,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert101 : Cert := (.leaf [(.rho 3, 1000), (.wedge 0 1 0 1 0, -20), (.wedge 0 1 0 1 1, -3), (.wedge 0 1 1 1 1, 17), (.wedge 1 0 0 1 0, 20), (.wedge 1 0 0 1 1, 20), (.wedge 1 0 1 1 0, -17), (.wedge 1 0 1 1 1, -17), (.wedge 1 1 0 1 0, -1), (.wedge 1 1 0 1 1, -1), (.wedge 1 1 1 1 0, -1), (.wedge 1 1 1 1 1, -1), (.wedge 1 3 1 2 0, -286), (.wedge 1 3 1 2 1, 714), (.wedge 3 1 0 1 0, 64), (.wedge 3 1 0 1 1, 64), (.wedge 3 1 1 1 0, 64), (.wedge 3 1 1 1 1, 64), (.wedge 3 1 1 2 0, -364), (.wedge 3 1 1 2 1, 286), (.wedge 3 2 0 2 1, 350), (.page 3 2 0 1 0, 650), (.page 3 2 0 1 1, -350), (.triples 1 1 1, -1), (.triples 3 1 1, 64), (.ysym2 0 1 1 0 1 0, 17), (.ysym2 0 1 1 0 1 1, 17), (.ysym1 0 1 1 1 0 0, 17), (.ysym1 0 1 1 1 0 1, 17), (.ysym1 0 1 1 1 1 0, 17), (.ysym1 0 1 1 1 1 1, 17), (.ysym1 1 0 1 0 0 0, 20), (.ysym1 1 0 1 0 0 1, 20), (.ysym1 1 0 1 0 1 0, 20), (.ysym1 1 0 1 0 1 1, 20), (.ysym1 1 3 2 1 1 0, 714), (.ysym1 3 1 2 1 0 0, 286), (.ysym2 3 1 2 1 0 1, 350), (.ysym1 3 1 2 1 1 0, 286), (.ysym2 3 2 1 0 1 0, 650)])

theorem no101 : NoHist [0, 0, 1, 28, 7, 0, 1] := noHist_of_cert [0, 0, 1, 28, 7, 0, 1] (c := cert101) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
