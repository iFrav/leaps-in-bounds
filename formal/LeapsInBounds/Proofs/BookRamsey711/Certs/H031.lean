module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 31: degrees 17:24,18:12,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert031 : Cert := (.leaf [(.rho 0, 51), (.rho 2, 445), (.wedge 0 0 0 0 0, 35), (.wedge 0 0 1 0 1, 12), (.wedge 0 0 0 1 0, -28), (.wedge 0 0 1 1 0, -24), (.wedge 0 0 1 2 0, 788), (.wedge 0 0 1 2 1, -508), (.wedge 0 1 0 1 0, -51), (.wedge 0 2 0 0 0, -807), (.wedge 0 2 1 0 0, 84), (.wedge 0 2 1 1 1, 1000), (.wedge 1 0 0 0 0, 43), (.wedge 1 0 0 0 1, -8), (.wedge 1 0 1 0 0, -8), (.wedge 1 0 1 0 1, -8), (.wedge 1 1 0 0 0, 10), (.wedge 1 1 0 0 1, -20), (.wedge 1 1 1 0 1, -20), (.wedge 1 1 0 1 0, -21), (.wedge 1 1 1 1 0, 20), (.wedge 1 1 1 2 0, -31), (.wedge 1 1 1 2 1, 348), (.wedge 1 2 0 1 0, 127), (.wedge 1 2 0 1 1, -297), (.wedge 2 0 0 0 0, 765), (.wedge 2 0 0 0 1, 84), (.wedge 2 0 1 0 0, 376), (.wedge 2 0 1 1 0, -403), (.page 0 0 0 0 0, -23), (.page 0 0 0 0 1, 28), (.page 0 0 1 0 0, -27), (.page 0 0 1 0 1, 24), (.page 0 2 1 1 0, -305), (.page 0 2 1 1 1, 508), (.page 1 1 0 0 0, 21), (.page 1 1 0 0 1, -30), (.page 1 1 1 0 0, 31), (.page 1 1 1 0 1, -20), (.page 2 0 0 0 0, 148), (.page 2 0 0 0 1, -297), (.page 2 0 1 0 0, 403), (.page 2 0 1 0 1, -292), (.page 2 0 1 1 1, 84), (.page 2 1 0 0 0, -148), (.page 2 1 0 0 1, 297), (.triples 0 0 0, 12), (.triples 1 0 0, -8), (.triples 1 1 0, -20), (.triples 2 0 0, 84), (.ysym1 0 0 0 0 0 1, 51), (.ysym2 0 0 0 0 1 0, 39), (.ysym2 0 0 0 1 0 1, 12), (.ysym2 0 0 2 0 0 1, 29), (.ysym1 0 0 2 1 0 1, 813), (.ysym2 0 0 2 1 1 0, 305), (.ysym2 0 1 0 0 0 0, 51), (.ysym2 0 1 0 0 1 0, 51), (.ysym2 0 2 0 0 0 0, 23), (.ysym1 0 2 0 1 0 0, 84), (.ysym1 0 2 0 1 0 1, 84), (.ysym2 0 2 0 1 1 1, 508), (.ysym1 0 2 1 1 1 0, 695), (.ysym1 1 0 0 0 0 0, 51), (.ysym1 1 0 0 0 0 1, 51), (.ysym1 1 0 1 0 0 0, 51), (.ysym1 1 0 1 0 1 0, 51), (.ysym2 1 1 0 0 0 0, 51), (.ysym2 1 1 0 1 0 0, 51), (.ysym1 1 1 1 0 1 0, 51), (.ysym2 1 1 1 1 0 0, 51), (.ysym2 1 1 2 0 0 0, 21), (.ysym2 1 1 2 1 0 1, 297), (.ysym1 1 1 2 1 1 0, 348), (.ysym1 1 2 1 0 0 0, 148), (.ysym2 1 2 1 0 0 1, 30), (.ysym1 2 0 0 0 0 0, 830), (.ysym1 2 0 0 0 1 0, 779), (.ysym2 2 0 0 1 0 0, 779), (.ysym2 2 0 1 0 0 0, 148), (.ysym2 2 1 0 0 0 1, 297), (.ysym1 2 1 1 0 0 1, 297)])

theorem no031 : NoHist [0, 0, 0, 24, 12, 0, 1] := noHist_of_cert [0, 0, 0, 24, 12, 0, 1] (c := cert031) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
