module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 1: degrees 17:2,18:35. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert001 : Cert := (.leaf [(.wedge 1 0 1 0 1, 75), (.wedge 1 0 0 1 1, 556), (.wedge 1 0 1 1 1, -647), (.wedge 1 1 0 1 0, 1), (.wedge 1 1 0 1 1, 1), (.wedge 1 1 1 1 0, 1), (.wedge 1 1 1 1 1, 1), (.page 1 0 0 1 0, -556), (.page 1 0 0 1 1, 444), (.page 1 0 1 1 0, -353), (.page 1 0 1 1 1, 647), (.triples 1 0 0, -278), (.triples 1 1 1, 1), (.ysym2 0 1 1 0 1 1, 1000), (.ysym1 0 1 1 1 0 1, 1000), (.ysym2 1 0 0 1 0 0, 278), (.ysym1 1 0 1 0 1 1, 1000)])

theorem no001 : NoHist [0, 0, 0, 2, 35, 0, 0] := noHist_of_cert [0, 0, 0, 2, 35, 0, 0] (c := cert001) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
