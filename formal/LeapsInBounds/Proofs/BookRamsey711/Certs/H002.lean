module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 2: degrees 17:4,18:33. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert002 : Cert := (.leaf [(.rho 0, 1000), (.rho 1, 412), (.wedge 0 0 0 0 0, 444), (.wedge 0 1 0 1 0, -28), (.wedge 0 1 0 1 1, 5), (.wedge 0 1 1 1 0, 5), (.wedge 0 1 1 1 1, 5), (.wedge 1 0 1 0 1, 353), (.wedge 1 0 0 1 0, -409), (.wedge 1 0 0 1 1, 588), (.wedge 1 0 1 1 1, -647), (.wedge 1 1 0 0 1, 158), (.wedge 1 1 1 0 0, 252), (.wedge 1 1 0 1 0, 4), (.wedge 1 1 1 1 1, 1), (.page 0 0 0 0 0, -444), (.page 0 0 0 0 1, 556), (.page 0 1 0 0 0, 444), (.page 0 1 0 0 1, -556), (.page 1 0 1 1 0, -353), (.page 1 0 1 1 1, 647), (.page 1 1 0 0 0, -3), (.page 1 1 0 1 0, 251), (.page 1 1 0 1 1, -158), (.page 1 1 1 0 0, -252), (.page 1 1 1 0 1, 160), (.triples 0 1 1, 5), (.triples 1 1 1, 1), (.ysym2 0 0 1 0 0 1, 556), (.ysym2 0 1 0 0 0 0, 444), (.ysym1 0 1 1 0 0 0, 412), (.ysym2 0 1 1 0 1 1, 588), (.ysym1 0 1 1 1 0 1, 588), (.ysym2 1 0 1 0 0 0, 3), (.ysym1 1 0 1 0 1 0, 588), (.ysym1 1 0 1 0 1 1, 588), (.ysym2 1 1 0 0 0 1, 409), (.ysym1 1 1 0 0 1 0, 409), (.ysym1 1 1 0 1 0 1, 412), (.ysym2 1 1 0 1 1 0, 412), (.ysym1 1 1 1 0 0 1, 3), (.ysym2 1 1 1 0 1 0, 253), (.ysym2 1 1 1 1 0 1, 159)])

theorem no002 : NoHist [0, 0, 0, 4, 33, 0, 0] := noHist_of_cert [0, 0, 0, 4, 33, 0, 0] (c := cert002) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
