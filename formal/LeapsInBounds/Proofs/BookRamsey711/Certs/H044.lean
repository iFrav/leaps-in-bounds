module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 44: degrees 17:28,18:9. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert044 : Cert := (.split 15 2 (.leaf [(.wedge 0 1 0 0 1, 346), (.wedge 0 1 1 0 0, 1981), (.wedge 0 1 0 1 1, -8261), (.wedge 1 0 0 0 0, 22), (.wedge 1 0 1 0 0, -2375), (.wedge 1 0 1 0 1, 22), (.wedge 1 0 0 1 1, 5556), (.wedge 1 0 1 1 0, 2614), (.page 0 1 0 1 0, -346), (.page 0 1 0 1 1, 242), (.page 0 1 1 0 0, 2724), (.page 0 1 1 0 1, -1981), (.page 1 0 0 1 0, -5556), (.page 1 0 0 1 1, 4444), (.page 1 0 1 0 0, 3268), (.page 1 0 1 0 1, -2614), (.triples 1 0 0, 22), (.ysym1 0 1 0 0 1 1, 588), (.ysym1 0 1 0 1 0 0, 4706), (.ysym2 0 1 1 0 1 1, 1981), (.ysym2 0 1 1 1 0 0, 8607), (.ysym2 1 0 0 0 1 1, 5011), (.ysym2 1 0 0 1 0 0, 5577), (.ysym1 1 0 1 0 1 1, 10000), (.ysym1 1 0 1 1 0 0, 5882)]) (.leaf [(.wedge 0 0 1 1 0, -80), (.wedge 0 0 1 1 1, 80), (.wedge 0 1 0 0 0, -100), (.wedge 0 1 0 0 1, -20), (.wedge 0 1 1 0 0, 80), (.wedge 1 0 0 0 0, 96), (.wedge 1 0 0 0 1, 13), (.wedge 1 0 1 0 1, -84), (.triples 1 0 0, -4), (.ysym1 0 0 1 1 1 0, 80), (.ysym2 0 0 1 1 1 1, 80), (.ysym2 0 1 0 0 1 0, 80), (.ysym1 0 1 0 1 0 0, 80), (.ysym1 0 1 0 1 0 1, 80), (.ysym1 0 1 0 1 1 1, 80), (.ysym1 1 0 0 0 0 0, 100), (.ysym1 1 0 0 0 0 1, 100), (.ysym1 1 0 0 0 1 0, 100), (.ysym1 1 0 0 0 1 1, 20), (.ysym2 1 0 0 1 0 0, 84), (.ysym2 1 0 0 1 0 1, 4)]))

theorem no044 : NoHist [0, 0, 0, 28, 9, 0, 0] := noHist_of_cert [0, 0, 0, 28, 9, 0, 0] (c := cert044) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
