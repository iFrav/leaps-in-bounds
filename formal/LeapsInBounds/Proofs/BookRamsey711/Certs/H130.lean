module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 130: degrees 16:2,17:18,18:17. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert130 : Cert := (.leaf [(.rho 2, 100), (.wedge 0 1 0 2 0, -12), (.wedge 0 2 1 0 0, 28), (.wedge 0 2 1 0 1, -65), (.wedge 0 2 0 1 1, -1), (.wedge 0 2 1 1 0, -7), (.wedge 0 2 0 2 1, -3), (.wedge 0 2 1 2 0, -27), (.wedge 0 2 1 2 1, 65), (.wedge 1 0 0 2 1, 12), (.wedge 1 2 1 0 0, 40), (.wedge 1 2 1 0 1, -48), (.wedge 1 2 0 2 1, -14), (.wedge 1 2 1 2 0, -36), (.wedge 1 2 1 2 1, 50), (.wedge 2 0 0 0 0, 3), (.wedge 2 0 0 1 0, 12), (.wedge 2 0 0 2 1, 40), (.wedge 2 0 1 2 1, -22), (.wedge 2 1 1 0 1, -9), (.wedge 2 2 0 0 1, -24), (.wedge 2 2 1 0 0, 15), (.wedge 2 2 1 0 1, -49), (.wedge 2 2 0 1 0, -1), (.wedge 2 2 0 1 1, -10), (.wedge 2 2 1 1 0, 14), (.wedge 2 2 1 2 0, -44), (.wedge 2 2 1 2 1, 51), (.page 0 2 1 0 0, 7), (.page 0 2 1 0 1, -5), (.page 2 0 0 0 1, -11), (.page 2 0 0 1 0, -40), (.page 2 0 0 1 1, 49), (.page 2 0 1 1 0, -31), (.page 2 0 1 1 1, 57), (.page 2 2 0 0 0, 1), (.page 2 2 0 0 1, 15), (.page 2 2 0 1 0, 46), (.page 2 2 0 1 1, -40), (.page 2 2 1 0 0, -14), (.page 2 2 1 1 0, 36), (.page 2 2 1 1 1, -50), (.triples 2 0 0, -8), (.triples 2 2 0, 1), (.triples 2 2 2, 1), (.ysym2 0 1 2 0 1 1, 12), (.ysym1 0 2 0 1 0 0, 24), (.ysym1 0 2 0 1 0 1, 23), (.ysym2 0 2 1 0 0 0, 12), (.ysym2 0 2 2 0 1 1, 86), (.ysym1 0 2 2 1 0 1, 53), (.ysym1 0 2 2 1 1 0, 65), (.ysym1 0 2 2 1 1 1, 65), (.ysym1 1 0 2 0 1 0, 12), (.ysym1 1 0 2 0 1 1, 12), (.ysym1 1 2 0 1 0 0, 40), (.ysym1 1 2 0 1 0 1, 40), (.ysym1 1 2 2 1 1 0, 50), (.ysym1 1 2 2 1 1 1, 50), (.ysym2 2 0 0 0 1 1, 57), (.ysym2 2 0 0 1 0 0, 32), (.ysym1 2 0 0 1 0 1, 65), (.ysym1 2 0 0 1 1 1, 65), (.ysym1 2 0 1 0 0 0, 12), (.ysym1 2 0 1 0 0 1, 1), (.ysym1 2 0 1 0 1 1, 1), (.ysym2 2 0 1 0 1 1, 48), (.ysym2 2 0 1 1 1 1, 57), (.ysym1 2 0 2 0 0 1, 3), (.ysym1 2 0 2 0 1 1, 89), (.ysym1 2 0 2 1 0 0, 20), (.ysym2 2 0 2 1 0 1, 65), (.ysym2 2 0 2 1 1 1, 100), (.ysym2 2 1 0 1 0 0, 40), (.ysym1 2 1 0 1 0 1, 48), (.ysym2 2 1 0 1 1 0, 31), (.ysym1 2 1 0 1 1 1, 48), (.ysym1 2 1 2 0 0 1, 14), (.ysym1 2 1 2 0 1 1, 14), (.ysym1 2 1 2 1 0 0, 36), (.ysym2 2 1 2 1 0 1, 50), (.ysym1 2 1 2 1 1 0, 36), (.ysym2 2 1 2 1 1 1, 50), (.ysym2 2 2 0 0 0 1, 14), (.ysym2 2 2 0 0 1 0, 20), (.ysym1 2 2 0 1 0 1, 14), (.ysym2 2 2 1 0 0 1, 14), (.ysym2 2 2 1 0 1 0, 36), (.ysym2 2 2 1 1 0 1, 14), (.ysym2 2 2 1 1 1 0, 36), (.ysym1 2 2 2 0 0 1, 14), (.ysym2 2 2 2 0 1 0, 59), (.ysym2 2 2 2 1 0 1, 41), (.ysym1 2 2 2 1 1 0, 86)])

theorem no130 : NoHist [0, 0, 2, 18, 17, 0, 0] := noHist_of_cert [0, 0, 2, 18, 17, 0, 0] (c := cert130) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
