module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 37: degrees 17:26,18:11. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert037 : Cert := (.split 0 23 (.leaf [(.wedge 0 1 1 0 0, 316), (.wedge 0 1 1 1 0, -684), (.wedge 1 0 0 0 0, 20), (.wedge 1 0 1 0 0, -293), (.wedge 1 0 1 0 1, 20), (.wedge 1 0 0 1 1, 556), (.wedge 1 0 1 1 0, 111), (.page 0 1 1 0 0, 434), (.page 0 1 1 0 1, -316), (.page 1 0 0 1 0, -556), (.page 1 0 0 1 1, 444), (.page 1 0 1 0 0, 139), (.page 1 0 1 0 1, -111), (.triples 1 0 0, 20), (.ysym1 0 1 0 1 0 0, 750), (.ysym2 0 1 1 0 1 1, 1000), (.ysym2 1 0 0 0 1 1, 424), (.ysym2 1 0 0 1 0 0, 576), (.ysym1 1 0 1 0 1 1, 1000), (.ysym1 1 0 1 1 0 0, 250)]) (.leaf [(.wedge 0 1 0 0 0, -425), (.wedge 0 1 0 0 1, 200), (.wedge 0 1 1 0 0, 1812), (.wedge 0 1 1 0 1, -425), (.wedge 0 1 1 1 0, -7763), (.wedge 1 0 0 0 1, -2951), (.wedge 1 0 0 1 1, 5312), (.wedge 1 0 1 1 0, 2361), (.page 0 1 0 1 0, -625), (.page 0 1 0 1 1, 437), (.page 0 1 1 0 0, 3076), (.page 0 1 1 0 1, -2237), (.page 1 0 0 1 0, -5312), (.page 1 0 0 1 1, 4250), (.page 1 0 1 0 0, 2951), (.page 1 0 1 0 1, -2361), (.triples 0 1 0, -425), (.ysym1 0 1 0 0 1 1, 1062), (.ysym1 0 1 0 1 0 0, 5312), (.ysym2 0 1 1 0 1 1, 10000), (.ysym2 0 1 1 1 0 0, 625), (.ysym2 1 0 0 0 1 1, 2361), (.ysym2 1 0 0 1 0 0, 8264), (.ysym1 1 0 1 0 1 1, 9562), (.ysym1 1 0 1 1 0 0, 5312)]))

theorem no037 : NoHist [0, 0, 0, 26, 11, 0, 0] := noHist_of_cert [0, 0, 0, 26, 11, 0, 0] (c := cert037) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
