module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 51: degrees 17:30,18:7. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert051 : Cert := (.split 12 3 (.leaf [(.wedge 0 1 0 0 1, 357), (.wedge 0 1 1 0 0, 1435), (.wedge 0 1 0 1 1, -8814), (.wedge 1 0 0 0 0, 26), (.wedge 1 0 0 0 1, -1800), (.wedge 1 0 1 0 1, 26), (.wedge 1 0 0 1 1, 5556), (.wedge 1 0 1 1 0, 3199), (.page 0 1 0 1 0, -357), (.page 0 1 0 1 1, 250), (.page 0 1 1 0 0, 1974), (.page 0 1 1 0 1, -1435), (.page 1 0 0 1 0, -5556), (.page 1 0 0 1 1, 4444), (.page 1 0 1 0 0, 3998), (.page 1 0 1 0 1, -3199), (.triples 1 0 0, 26), (.ysym1 0 1 0 0 1 1, 606), (.ysym1 0 1 0 1 0 0, 3409), (.ysym2 0 1 1 0 1 1, 1435), (.ysym2 0 1 1 1 0 0, 9171), (.ysym2 1 0 0 0 1 1, 3225), (.ysym2 1 0 0 1 0 0, 7381), (.ysym1 1 0 1 0 1 1, 10000), (.ysym1 1 0 1 1 0 0, 7197)]) (.leaf [(.wedge 0 0 0 1 0, -75), (.wedge 0 0 0 1 1, 75), (.wedge 0 0 1 1 1, 75), (.wedge 0 1 0 0 0, -25), (.wedge 0 1 0 0 1, -100), (.wedge 1 0 0 0 0, 93), (.wedge 1 0 0 0 1, 12), (.wedge 1 0 1 0 1, -82), (.triples 1 0 0, -7), (.ysym1 0 0 1 0 1 0, 75), (.ysym2 0 0 1 0 1 1, 75), (.ysym2 0 0 1 1 0 1, 75), (.ysym1 0 0 1 1 1 0, 75), (.ysym2 0 0 1 1 1 1, 75), (.ysym2 0 1 0 0 0 0, 75), (.ysym1 0 1 0 1 0 1, 75), (.ysym1 0 1 0 1 1 1, 75), (.ysym1 1 0 0 0 0 0, 100), (.ysym1 1 0 0 0 0 1, 100), (.ysym1 1 0 0 0 1 0, 25), (.ysym1 1 0 0 0 1 1, 25), (.ysym2 1 0 0 1 0 0, 7), (.ysym2 1 0 0 1 0 1, 7)]))

theorem no051 : NoHist [0, 0, 0, 30, 7, 0, 0] := noHist_of_cert [0, 0, 0, 30, 7, 0, 0] (c := cert051) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
