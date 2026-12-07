module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 214: degrees 16:7,17:30. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert214 : Cert := (.leaf [(.rho 0, 6), (.rho 1, 6), (.wedge 0 0 0 0 0, 3), (.wedge 0 0 0 0 1, -6), (.wedge 0 0 1 0 1, 4), (.wedge 0 0 0 1 0, -3), (.wedge 0 1 0 0 1, 184), (.wedge 0 1 1 0 0, 502), (.wedge 0 1 1 0 1, -2), (.wedge 0 1 0 1 0, 47), (.wedge 0 1 0 1 1, -220), (.wedge 0 1 1 1 1, 47), (.wedge 1 0 0 0 0, 3), (.wedge 1 0 0 0 1, -703), (.wedge 1 0 0 1 1, 297), (.wedge 1 1 1 0 1, -2), (.wedge 1 1 0 1 0, -1), (.wedge 1 1 0 1 1, -10), (.wedge 1 1 1 1 0, -4), (.page 0 0 0 0 0, -3), (.page 0 0 0 0 1, 3), (.page 0 0 1 0 1, 2), (.page 0 0 1 1 1, -4), (.page 0 1 0 1 0, -184), (.page 0 1 0 1 1, 184), (.page 0 1 1 0 0, 498), (.page 0 1 1 0 1, -502), (.page 0 1 1 1 1, 6), (.page 1 0 0 0 0, 3), (.page 1 0 0 0 1, -3), (.page 1 0 0 1 0, -297), (.page 1 0 0 1 1, 334), (.page 1 1 0 0 0, -3), (.page 1 1 0 1 0, 3), (.page 1 1 1 0 1, 2), (.page 1 1 1 1 1, -4), (.triples 0 1 1, 47), (.triples 1 1 1, -4), (.ysym1 0 0 0 0 0 1, 6), (.ysym2 0 0 0 1 0 1, 6), (.ysym1 0 0 0 1 1 0, 4), (.ysym1 0 0 1 1 0 1, 2), (.ysym2 0 0 1 1 1 0, 2), (.ysym2 0 1 0 0 0 0, 6), (.ysym1 0 1 0 0 1 1, 368), (.ysym1 0 1 0 1 0 0, 1000), (.ysym2 0 1 0 1 1 1, 4), (.ysym2 0 1 1 0 1 1, 549), (.ysym2 0 1 1 1 0 0, 451), (.ysym1 0 1 1 1 1 1, 6), (.ysym1 1 0 0 0 0 0, 6), (.ysym2 1 0 0 1 0 0, 1000), (.ysym2 1 0 1 0 0 0, 3), (.ysym1 1 0 1 0 1 1, 632), (.ysym2 1 0 1 1 1 1, 6), (.ysym2 1 1 0 0 0 1, 3), (.ysym1 1 1 0 0 1 0, 3), (.ysym1 1 1 0 1 0 1, 2), (.ysym1 1 1 1 0 0 1, 3), (.ysym2 1 1 1 1 0 1, 6), (.ysym1 1 1 1 1 1 0, 4)])

theorem no214 : NoHist [0, 0, 7, 30, 0, 0, 0] := noHist_of_cert [0, 0, 7, 30, 0, 0, 0] (c := cert214) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
