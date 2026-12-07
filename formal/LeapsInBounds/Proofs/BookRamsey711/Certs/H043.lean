module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 43: degrees 17:28,18:8,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert043 : Cert := (.leaf [(.rho 2, 76), (.wedge 0 2 1 0 0, 8), (.wedge 0 2 1 0 1, -32), (.wedge 0 2 1 1 1, 100), (.wedge 2 0 0 0 0, 8), (.wedge 2 0 1 0 0, 47), (.wedge 2 0 0 1 1, 38), (.wedge 2 0 1 1 0, -49), (.wedge 2 1 0 1 1, 27), (.page 0 2 1 1 0, -19), (.page 0 2 1 1 1, 32), (.page 2 0 0 1 0, -38), (.page 2 0 0 1 1, 26), (.page 2 0 1 0 1, -5), (.page 2 0 1 1 1, 8), (.page 2 1 0 1 0, 49), (.page 2 1 0 1 1, -27), (.triples 2 0 0, 8), (.ysym1 0 2 0 1 0 0, 8), (.ysym1 0 2 0 1 0 1, 8), (.ysym1 0 2 1 1 1 0, 81), (.ysym2 2 0 0 0 1 1, 17), (.ysym2 2 0 0 1 0 0, 47), (.ysym1 2 0 0 1 0 1, 51), (.ysym2 2 0 1 1 0 1, 27), (.ysym2 2 1 0 0 1 0, 49)])

theorem no043 : NoHist [0, 0, 0, 28, 8, 0, 1] := noHist_of_cert [0, 0, 0, 28, 8, 0, 1] (c := cert043) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
