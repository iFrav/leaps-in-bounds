module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 263: degrees 15:1,16:3,17:33. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert263 : Cert := (.leaf [(.rho 0, 89), (.wedge 0 1 1 1 0, 38), (.wedge 0 1 1 2 0, -51), (.wedge 0 2 1 1 0, 10), (.wedge 0 2 0 2 1, 12), (.wedge 0 2 1 2 1, 2), (.wedge 2 0 0 1 0, 100), (.wedge 2 0 0 2 0, -7), (.wedge 2 0 0 2 1, 2), (.page 0 1 1 0 0, -38), (.page 0 1 1 0 1, 51), (.page 0 2 0 0 0, 2), (.page 0 2 0 1 0, -2), (.page 0 2 1 0 0, 9), (.page 0 2 1 0 1, -10), (.page 2 0 0 0 0, 7), (.page 2 0 0 0 1, -9), (.triples 0 2 2, 2), (.ysym2 0 2 1 0 1 0, 89), (.ysym1 0 2 2 0 1 0, 16), (.ysym2 0 2 2 0 1 1, 12), (.ysym2 0 2 2 1 0 0, 8), (.ysym1 2 0 1 0 0 1, 91), (.ysym1 2 0 2 0 1 0, 2), (.ysym1 2 0 2 0 1 1, 2)])

theorem no263 : NoHist [0, 1, 3, 33, 0, 0, 0] := noHist_of_cert [0, 1, 3, 33, 0, 0, 0] (c := cert263) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
