module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 7: degrees 17:10,18:27. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert007 : Cert := (.leaf [(.rho 0, 98), (.rho 1, 98), (.wedge 0 0 0 0 0, 44), (.wedge 0 0 0 0 1, -98), (.wedge 0 0 1 0 1, 61), (.wedge 0 0 0 1 0, -54), (.wedge 0 1 0 0 1, 1713), (.wedge 0 1 1 0 0, 4241), (.wedge 0 1 1 0 1, -37), (.wedge 0 1 0 1 0, 455), (.wedge 0 1 0 1 1, -3137), (.wedge 0 1 1 1 1, 455), (.wedge 1 0 0 0 0, 58), (.wedge 1 0 1 0 0, -6062), (.wedge 1 0 0 1 1, 3938), (.wedge 1 0 1 1 1, -35), (.wedge 1 1 0 1 0, -23), (.wedge 1 1 0 1 1, -161), (.wedge 1 1 1 1 0, -63), (.page 0 0 0 0 0, -44), (.page 0 0 0 1 0, 54), (.page 0 0 1 1 0, 37), (.page 0 0 1 1 1, -61), (.page 0 1 0 0 0, 40), (.page 0 1 0 1 0, -1713), (.page 0 1 0 1 1, 1159), (.page 0 1 1 0 0, 5759), (.page 0 1 1 0 1, -4241), (.page 0 1 1 1 1, 98), (.page 1 0 0 0 1, -58), (.page 1 0 0 1 0, -3938), (.page 1 0 0 1 1, 3191), (.page 1 1 0 0 0, -40), (.page 1 1 0 1 0, 58), (.page 1 1 1 0 1, 35), (.page 1 1 1 1 1, -63), (.triples 0 1 1, 455), (.triples 1 1 1, -63), (.ysym1 0 0 0 0 0 1, 44), (.ysym2 0 0 0 1 0 1, 98), (.ysym1 0 0 0 1 1 0, 98), (.ysym1 0 0 1 0 1 0, 54), (.ysym2 0 0 1 1 1 0, 37), (.ysym2 0 1 0 0 0 0, 98), (.ysym1 0 1 0 0 1 1, 2872), (.ysym1 0 1 0 1 0 0, 10000), (.ysym2 0 1 0 1 1 1, 61), (.ysym1 0 1 1 0 0 0, 40), (.ysym2 0 1 1 0 1 1, 4696), (.ysym2 0 1 1 1 0 0, 5304), (.ysym1 0 1 1 1 1 1, 98), (.ysym1 1 0 0 0 0 0, 58), (.ysym2 1 0 0 0 1 1, 6062), (.ysym2 1 0 0 1 0 0, 3938), (.ysym2 1 0 1 0 0 0, 40), (.ysym1 1 0 1 0 1 1, 7128), (.ysym2 1 0 1 1 1 1, 63), (.ysym2 1 1 0 0 0 1, 58), (.ysym1 1 1 0 0 1 0, 58), (.ysym1 1 1 0 1 0 1, 35), (.ysym2 1 1 0 1 1 0, 35), (.ysym1 1 1 1 0 0 1, 40), (.ysym2 1 1 1 1 0 1, 98), (.ysym1 1 1 1 1 1 0, 63)])

theorem no007 : NoHist [0, 0, 0, 10, 27, 0, 0] := noHist_of_cert [0, 0, 0, 10, 27, 0, 0] (c := cert007) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
