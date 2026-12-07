module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 70: degrees 16:1,17:4,18:32. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert070 : Cert := (.leaf [(.rho 0, 8437), (.rho 1, 1839), (.rho 2, 4643), (.wedge 0 2 0 2 0, -272), (.wedge 0 2 1 2 1, 272), (.wedge 1 0 0 1 0, 817), (.wedge 1 1 1 2 0, 40), (.wedge 1 1 1 2 1, -40), (.wedge 1 2 0 0 0, 130), (.wedge 1 2 1 1 1, -3), (.wedge 1 2 0 2 1, -1152), (.wedge 1 2 1 2 0, -1639), (.wedge 1 2 1 2 1, 2962), (.wedge 2 0 0 1 0, 3180), (.wedge 2 0 0 1 1, -624), (.wedge 2 0 1 1 1, 5072), (.wedge 2 0 0 2 1, 4712), (.wedge 2 0 1 2 1, -4928), (.wedge 2 1 0 0 0, 40), (.wedge 2 1 0 0 1, -528), (.wedge 2 1 0 2 1, 624), (.wedge 2 1 1 2 0, -631), (.wedge 2 2 0 0 0, -1191), (.wedge 2 2 0 0 1, 1534), (.wedge 2 2 1 0 1, -1639), (.wedge 2 2 0 2 0, 19), (.wedge 2 2 0 2 1, -2799), (.wedge 2 2 1 2 1, 3024), (.page 0 1 0 0 0, -3996), (.page 0 1 0 0 1, 4440), (.page 0 2 0 0 0, 272), (.page 0 2 0 0 1, -4440), (.page 0 2 0 1 1, 4138), (.page 1 0 0 0 0, -817), (.page 1 0 0 0 1, 1022), (.page 2 0 0 0 0, 1191), (.page 2 0 0 0 1, -3180), (.page 2 0 0 1 1, 1150), (.page 2 0 1 1 0, -5072), (.page 2 0 1 1 1, 9299), (.page 2 1 0 0 1, -40), (.page 2 1 0 1 0, -624), (.page 2 1 0 1 1, 528), (.page 2 1 1 0 0, 624), (.page 2 1 1 0 1, -525), (.page 2 1 1 1 1, 43), (.page 2 2 0 0 1, 1192), (.page 2 2 0 1 0, 1645), (.page 2 2 0 1 1, -1806), (.page 2 2 1 1 0, 1639), (.page 2 2 1 1 1, -3004), (.triples 2 2 2, 19), (.ysym1 0 1 2 0 0 0, 647), (.ysym2 0 1 2 0 0 1, 4440), (.ysym2 0 2 1 0 0 0, 4643), (.ysym2 0 2 2 0 1 1, 10000), (.ysym1 0 2 2 1 0 1, 10000), (.ysym1 0 2 2 1 1 0, 272), (.ysym1 0 2 2 1 1 1, 272), (.ysym2 1 0 2 0 0 1, 1022), (.ysym2 1 1 2 1 0 0, 40), (.ysym1 1 1 2 1 0 1, 40), (.ysym2 1 2 0 0 0 0, 171), (.ysym1 1 2 0 0 0 1, 1152), (.ysym1 1 2 1 0 1 0, 40), (.ysym2 1 2 1 1 1 1, 40), (.ysym1 1 2 2 1 1 0, 2962), (.ysym1 1 2 2 1 1 1, 2962), (.ysym1 2 0 1 0 0 0, 4371), (.ysym2 2 0 1 0 1 1, 525), (.ysym2 2 0 2 0 0 0, 1191), (.ysym1 2 0 2 0 1 0, 4712), (.ysym1 2 0 2 0 1 1, 5862), (.ysym2 2 0 2 1 0 1, 272), (.ysym2 2 0 2 1 1 1, 4643), (.ysym1 2 1 0 0 0 0, 40), (.ysym2 2 1 0 1 0 0, 624), (.ysym2 2 1 1 0 1 1, 528), (.ysym2 2 1 1 1 0 0, 624), (.ysym1 2 1 1 1 0 1, 3), (.ysym1 2 1 1 1 1 1, 43), (.ysym1 2 1 2 0 0 1, 1152), (.ysym1 2 1 2 0 1 1, 1152), (.ysym1 2 1 2 1 0 0, 1639), (.ysym2 2 1 2 1 0 1, 1806), (.ysym1 2 1 2 1 1 0, 1639), (.ysym2 2 1 2 1 1 1, 3004), (.ysym2 2 2 0 0 0 1, 3180), (.ysym1 2 2 0 0 1 0, 3179), (.ysym2 2 2 1 0 0 1, 1192), (.ysym2 2 2 1 0 1 0, 1645), (.ysym2 2 2 1 1 1 0, 1639), (.ysym1 2 2 2 0 0 1, 1192), (.ysym2 2 2 2 0 1 0, 19), (.ysym2 2 2 2 1 0 1, 4624), (.ysym1 2 2 2 1 1 0, 4643)])

theorem no070 : NoHist [0, 0, 1, 4, 32, 0, 0] := noHist_of_cert [0, 0, 1, 4, 32, 0, 0] (c := cert070) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
