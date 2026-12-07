module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 17: degrees 17:18,18:17,19:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert017 : Cert := (.leaf [(.rho 0, 74), (.wedge 0 0 0 0 0, 35), (.wedge 0 0 1 0 0, -29), (.wedge 0 0 0 1 0, -13), (.wedge 0 0 0 1 1, 2), (.wedge 0 0 0 2 0, -50), (.wedge 0 0 0 2 1, 18), (.wedge 0 1 0 0 1, -5), (.wedge 0 1 0 2 0, -6), (.wedge 0 2 1 0 0, 38), (.wedge 0 2 0 2 0, 10), (.wedge 1 0 0 0 0, 43), (.wedge 1 0 0 0 1, -31), (.wedge 1 0 1 0 0, -5), (.wedge 1 0 1 0 1, -5), (.wedge 1 0 0 2 0, -4), (.wedge 1 0 0 2 1, 16), (.wedge 1 2 0 0 0, -32), (.wedge 1 2 1 0 0, 38), (.wedge 2 0 0 0 0, 60), (.wedge 2 0 1 0 1, -6), (.wedge 2 0 0 2 0, -12), (.wedge 2 0 0 2 1, 38), (.wedge 2 0 1 2 1, 16), (.wedge 2 1 0 0 0, 2), (.wedge 2 1 1 0 1, -22), (.page 0 0 0 0 0, -33), (.page 0 0 0 0 1, 41), (.page 0 0 1 0 0, -41), (.page 0 0 1 0 1, 33), (.page 0 0 1 1 0, 2), (.page 0 0 1 1 1, 2), (.page 0 2 0 0 0, 9), (.page 0 2 0 0 1, -10), (.page 0 2 0 1 0, -2), (.page 0 2 1 0 0, 14), (.page 0 2 1 0 1, -16), (.page 0 2 1 1 1, 16), (.page 2 0 0 0 0, 30), (.page 2 0 0 1 0, -38), (.page 2 0 1 0 0, 22), (.page 2 0 1 1 0, -16), (.page 2 0 1 1 1, 6), (.triples 0 0 0, 2), (.triples 0 0 1, 2), (.triples 0 0 2, 18), (.triples 1 0 0, -5), (.ysym1 0 0 0 0 0 1, 74), (.ysym2 0 0 0 0 1 0, 72), (.ysym2 0 0 0 1 0 1, 2), (.ysym2 0 0 1 0 0 1, 26), (.ysym2 0 0 1 1 0 1, 31), (.ysym1 0 0 2 0 1 0, 26), (.ysym1 0 0 2 1 0 1, 16), (.ysym2 0 1 0 0 0 0, 48), (.ysym1 0 1 0 0 0 1, 26), (.ysym2 0 1 0 0 1 0, 43), (.ysym1 0 1 0 0 1 1, 26), (.ysym1 0 1 2 0 0 0, 4), (.ysym2 0 1 2 0 0 1, 10), (.ysym1 0 1 2 0 1 0, 4), (.ysym2 0 1 2 0 1 1, 16), (.ysym2 0 2 0 0 0 0, 100), (.ysym2 0 2 0 0 1 0, 58), (.ysym1 0 2 0 1 0 0, 26), (.ysym2 0 2 0 1 0 0, 26), (.ysym1 0 2 0 1 0 1, 22), (.ysym2 0 2 0 1 1 1, 16), (.ysym2 0 2 1 0 0 0, 9), (.ysym1 0 2 1 1 0 0, 10), (.ysym2 0 2 1 1 0 0, 4), (.ysym1 0 2 1 1 1 1, 16), (.ysym1 0 2 2 0 1 0, 12), (.ysym2 0 2 2 0 1 1, 16), (.ysym2 0 2 2 1 0 0, 14), (.ysym1 1 0 0 0 0 0, 48), (.ysym1 1 0 0 0 0 1, 48), (.ysym1 1 0 2 0 1 0, 16), (.ysym1 1 0 2 0 1 1, 16), (.ysym1 1 2 0 1 0 0, 38), (.ysym1 1 2 0 1 0 1, 38), (.ysym1 2 0 0 0 0 0, 91), (.ysym1 2 0 0 0 0 1, 60), (.ysym1 2 0 0 0 1 0, 10), (.ysym2 2 0 0 1 0 0, 48), (.ysym2 2 0 1 0 0 0, 30), (.ysym1 2 0 1 0 0 1, 2), (.ysym2 2 0 1 1 0 0, 32), (.ysym2 2 0 1 1 1 1, 22), (.ysym1 2 0 2 0 1 1, 16), (.ysym1 2 1 0 0 0 0, 32), (.ysym2 2 1 0 0 0 1, 2), (.ysym1 2 1 0 0 1 0, 32), (.ysym2 2 1 0 1 0 0, 38), (.ysym2 2 1 0 1 1 0, 16)])

theorem no017 : NoHist [0, 0, 0, 18, 17, 2, 0] := noHist_of_cert [0, 0, 0, 18, 17, 2, 0] (c := cert017) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
