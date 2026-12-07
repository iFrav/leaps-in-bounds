module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 138: degrees 16:2,17:24,18:11. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert138 : Cert := (.leaf [(.rho 2, 100), (.wedge 0 1 0 1 0, 2), (.wedge 0 1 0 1 1, 2), (.wedge 0 1 1 1 0, 2), (.wedge 0 1 1 1 1, 2), (.wedge 0 1 0 2 0, -17), (.wedge 0 1 1 2 1, 22), (.wedge 0 2 1 0 0, 39), (.wedge 0 2 1 0 1, -40), (.wedge 0 2 1 1 0, 1), (.wedge 0 2 1 2 0, -66), (.wedge 0 2 1 2 1, 39), (.wedge 1 0 0 2 1, 17), (.wedge 1 0 1 2 1, -22), (.wedge 1 2 1 0 0, 44), (.wedge 1 2 1 0 1, -18), (.wedge 1 2 0 2 1, -16), (.wedge 1 2 1 2 0, -36), (.wedge 1 2 1 2 1, 48), (.wedge 2 0 0 0 0, 8), (.wedge 2 0 0 1 0, 8), (.wedge 2 0 1 1 0, -22), (.wedge 2 0 1 1 1, -22), (.wedge 2 0 0 2 0, -9), (.wedge 2 0 0 2 1, 44), (.wedge 2 1 1 2 0, -9), (.wedge 2 2 1 0 0, 16), (.wedge 2 2 1 0 1, -31), (.wedge 2 2 1 1 0, 16), (.wedge 2 2 1 2 0, -45), (.wedge 2 2 1 2 1, 48), (.page 0 2 1 0 0, 21), (.page 0 2 1 0 1, -17), (.page 2 0 0 0 0, 9), (.page 2 0 0 0 1, -8), (.page 2 0 0 1 0, -44), (.page 2 0 0 1 1, 40), (.page 2 0 1 1 0, -22), (.page 2 0 1 1 1, 40), (.page 2 2 0 0 1, 16), (.page 2 2 0 1 0, 45), (.page 2 2 0 1 1, -39), (.page 2 2 1 0 0, -16), (.page 2 2 1 1 0, 36), (.page 2 2 1 1 1, -48), (.triples 0 1 1, 2), (.ysym2 0 1 2 0 1 1, 17), (.ysym1 0 1 2 1 0 1, 22), (.ysym2 0 1 2 1 1 0, 22), (.ysym1 0 1 2 1 1 1, 22), (.ysym1 0 2 0 1 0 0, 44), (.ysym1 0 2 0 1 0 1, 22), (.ysym2 0 2 1 0 0 0, 17), (.ysym2 0 2 1 0 1 1, 22), (.ysym1 0 2 1 1 0 0, 22), (.ysym1 0 2 1 1 1 0, 22), (.ysym2 0 2 2 0 1 1, 83), (.ysym1 0 2 2 1 1 0, 39), (.ysym1 0 2 2 1 1 1, 39), (.ysym1 1 0 2 0 1 0, 17), (.ysym1 1 0 2 0 1 1, 17), (.ysym1 1 2 0 1 0 0, 44), (.ysym1 1 2 0 1 0 1, 44), (.ysym1 1 2 2 1 1 0, 48), (.ysym1 1 2 2 1 1 1, 48), (.ysym2 2 0 0 0 1 1, 40), (.ysym2 2 0 0 1 0 0, 44), (.ysym1 2 0 0 1 0 1, 40), (.ysym1 2 0 0 1 1 1, 40), (.ysym1 2 0 1 0 0 0, 17), (.ysym1 2 0 1 0 1 1, 22), (.ysym2 2 0 1 0 1 1, 18), (.ysym2 2 0 1 1 1 1, 18), (.ysym1 2 0 2 0 1 1, 83), (.ysym1 2 0 2 1 0 0, 44), (.ysym2 2 0 2 1 0 1, 39), (.ysym2 2 0 2 1 1 1, 79), (.ysym2 2 1 0 1 0 0, 44), (.ysym1 2 1 0 1 0 1, 18), (.ysym2 2 1 0 1 1 0, 44), (.ysym1 2 1 0 1 1 1, 18), (.ysym1 2 1 2 0 0 1, 16), (.ysym1 2 1 2 0 1 1, 16), (.ysym1 2 1 2 1 0 0, 36), (.ysym2 2 1 2 1 0 1, 39), (.ysym1 2 1 2 1 1 0, 36), (.ysym2 2 1 2 1 1 1, 48), (.ysym2 2 2 0 0 0 1, 17), (.ysym1 2 2 0 0 1 0, 1), (.ysym2 2 2 0 0 1 0, 44), (.ysym1 2 2 0 1 0 1, 16), (.ysym2 2 2 0 1 1 0, 21), (.ysym2 2 2 1 0 0 1, 16), (.ysym2 2 2 1 0 1 0, 45), (.ysym2 2 2 1 1 0 1, 16), (.ysym2 2 2 1 1 1 0, 36), (.ysym1 2 2 2 0 0 1, 16), (.ysym2 2 2 2 0 1 0, 61), (.ysym2 2 2 2 1 0 1, 39), (.ysym1 2 2 2 1 1 0, 84)])

theorem no138 : NoHist [0, 0, 2, 24, 11, 0, 0] := noHist_of_cert [0, 0, 2, 24, 11, 0, 0] (c := cert138) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
