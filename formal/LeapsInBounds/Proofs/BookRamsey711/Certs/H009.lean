module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 9: degrees 17:12,18:25. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert009 : Cert := (.leaf [(.wedge 0 1 0 0 1, 118), (.wedge 0 1 1 0 0, 421), (.wedge 0 1 0 1 0, 47), (.wedge 0 1 0 1 1, -368), (.wedge 0 1 1 1 1, 47), (.wedge 1 0 0 0 1, -556), (.wedge 1 0 0 1 1, 444), (.wedge 1 1 0 1 0, -9), (.wedge 1 1 0 1 1, -9), (.wedge 1 1 1 1 0, -9), (.wedge 1 1 1 1 1, -9), (.page 0 1 0 1 0, -118), (.page 0 1 0 1 1, 82), (.page 0 1 1 0 0, 579), (.page 0 1 1 0 1, -421), (.page 1 0 0 1 0, -444), (.page 1 0 0 1 1, 356), (.triples 0 1 1, 47), (.triples 1 1 1, -9), (.ysym1 0 1 0 0 1 1, 200), (.ysym1 0 1 0 1 0 0, 1000), (.ysym2 0 1 1 0 1 1, 468), (.ysym2 0 1 1 1 0 0, 532), (.ysym2 1 0 0 1 0 0, 1000), (.ysym1 1 0 1 0 1 1, 800)])

theorem no009 : NoHist [0, 0, 0, 12, 25, 0, 0] := noHist_of_cert [0, 0, 0, 12, 25, 0, 0] (c := cert009) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
