module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 166: degrees 16:3,17:22,18:12. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert166 : Cert := (.leaf [(.rho 2, 100), (.wedge 0 2 1 0 0, 39), (.wedge 0 2 1 0 1, -42), (.wedge 0 2 0 1 0, -14), (.wedge 0 2 1 1 0, 1), (.wedge 0 2 1 1 1, 20), (.wedge 0 2 0 2 0, 5), (.wedge 0 2 0 2 1, -49), (.wedge 0 2 1 2 1, 51), (.wedge 1 0 0 2 1, 14), (.wedge 1 0 1 2 1, -20), (.wedge 1 2 1 0 0, 43), (.wedge 1 2 1 0 1, -22), (.wedge 1 2 0 2 1, -16), (.wedge 1 2 1 2 0, -36), (.wedge 1 2 1 2 1, 48), (.wedge 2 0 0 0 0, 8), (.wedge 2 0 0 1 0, 8), (.wedge 2 0 1 1 0, -20), (.wedge 2 0 0 2 1, 43), (.wedge 2 1 1 0 1, -20), (.wedge 2 1 0 2 1, 16), (.wedge 2 2 1 0 0, 23), (.wedge 2 2 1 0 1, -33), (.wedge 2 2 0 1 1, -9), (.wedge 2 2 1 2 0, -45), (.wedge 2 2 1 2 1, 48), (.page 0 2 1 0 0, 19), (.page 0 2 1 0 1, -16), (.page 2 0 0 0 0, 7), (.page 2 0 0 0 1, -8), (.page 2 0 0 1 0, -43), (.page 2 0 0 1 1, 42), (.page 2 0 1 1 0, -23), (.page 2 0 1 1 1, 42), (.page 2 2 0 0 1, 16), (.page 2 2 0 1 0, 45), (.page 2 2 0 1 1, -39), (.page 2 2 1 0 0, -16), (.page 2 2 1 1 0, 36), (.page 2 2 1 1 1, -48), (.triples 0 2 2, 5), (.triples 2 2 0, 7), (.ysym2 0 1 2 0 0 1, 14), (.ysym2 0 1 2 0 1 1, 14), (.ysym1 0 1 2 1 0 1, 20), (.ysym1 0 1 2 1 1 1, 20), (.ysym1 0 2 0 1 0 0, 43), (.ysym1 0 2 0 1 0 1, 23), (.ysym2 0 2 1 0 1 1, 20), (.ysym1 0 2 1 1 0 0, 20), (.ysym1 0 2 1 1 1 0, 20), (.ysym2 0 2 1 1 1 1, 20), (.ysym2 0 2 2 0 1 1, 32), (.ysym2 0 2 2 1 0 0, 52), (.ysym1 0 2 2 1 0 1, 11), (.ysym1 0 2 2 1 1 0, 46), (.ysym1 0 2 2 1 1 1, 46), (.ysym1 1 0 2 0 1 0, 14), (.ysym1 1 0 2 0 1 1, 14), (.ysym1 1 2 0 1 0 0, 43), (.ysym1 1 2 0 1 0 1, 43), (.ysym1 1 2 2 1 1 0, 48), (.ysym1 1 2 2 1 1 1, 48), (.ysym2 2 0 0 0 1 1, 42), (.ysym2 2 0 0 1 0 0, 43), (.ysym1 2 0 0 1 0 1, 42), (.ysym1 2 0 0 1 1 1, 42), (.ysym1 2 0 1 0 0 0, 14), (.ysym1 2 0 1 0 1 1, 20), (.ysym2 2 0 1 0 1 1, 22), (.ysym2 2 0 1 1 1 1, 42), (.ysym2 2 0 2 0 0 0, 7), (.ysym1 2 0 2 0 0 1, 2), (.ysym1 2 0 2 0 1 1, 86), (.ysym1 2 0 2 1 0 0, 38), (.ysym2 2 0 2 1 0 1, 46), (.ysym2 2 0 2 1 1 1, 88), (.ysym2 2 1 0 1 0 0, 43), (.ysym1 2 1 0 1 0 1, 22), (.ysym2 2 1 0 1 1 0, 23), (.ysym1 2 1 0 1 1 1, 22), (.ysym1 2 1 2 0 0 1, 16), (.ysym2 2 1 2 0 1 0, 16), (.ysym1 2 1 2 0 1 1, 16), (.ysym1 2 1 2 1 0 0, 36), (.ysym2 2 1 2 1 0 1, 48), (.ysym1 2 1 2 1 1 0, 36), (.ysym2 2 1 2 1 1 1, 48), (.ysym2 2 2 0 0 0 1, 9), (.ysym2 2 2 0 0 1 0, 38), (.ysym1 2 2 0 1 0 1, 16), (.ysym2 2 2 0 1 1 0, 12), (.ysym2 2 2 1 0 0 1, 16), (.ysym2 2 2 1 0 1 0, 36), (.ysym2 2 2 1 1 1 0, 36), (.ysym1 2 2 2 0 0 1, 16), (.ysym2 2 2 2 0 1 0, 61), (.ysym2 2 2 2 1 0 1, 39), (.ysym1 2 2 2 1 1 0, 84)])

theorem no166 : NoHist [0, 0, 3, 22, 12, 0, 0] := noHist_of_cert [0, 0, 3, 22, 12, 0, 0] (c := cert166) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
