module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 18: degrees 17:18,18:19. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert018 : Cert := (.split 0 17 (.leaf [(.wedge 0 1 1 0 0, 52632), (.wedge 0 1 1 1 0, -47368), (.wedge 1 0 0 0 0, 6536), (.wedge 1 0 0 0 1, -31373), (.wedge 1 0 1 0 1, -5229), (.wedge 1 0 0 1 1, 43791), (.wedge 1 1 1 0 0, 11765), (.wedge 1 1 1 0 1, -11765), (.page 0 1 1 0 0, 47368), (.page 0 1 1 0 1, -34450), (.page 1 0 0 1 0, -55556), (.page 1 0 0 1 1, 44444), (.page 1 0 1 1 0, -6417), (.page 1 0 1 1 1, 11765), (.triples 1 0 0, 6536), (.ysym1 0 1 0 1 0 0, 100000), (.ysym1 0 1 0 1 0 1, 18182), (.ysym2 0 1 1 0 1 1, 88235), (.ysym1 0 1 1 1 0 1, 6417), (.ysym2 1 0 0 0 1 1, 6536), (.ysym2 1 0 0 1 0 0, 93464), (.ysym1 1 0 1 0 1 1, 88235), (.ysym2 1 0 1 1 1 1, 11765), (.ysym2 1 1 0 1 0 0, 11765), (.ysym1 1 1 0 1 0 1, 11765)]) (.leaf [(.wedge 0 1 1 0 0, 368), (.wedge 0 1 0 1 1, -632), (.wedge 1 0 1 0 0, -389), (.wedge 1 0 0 1 0, -56), (.wedge 1 0 0 1 1, 500), (.wedge 1 0 1 1 1, -56), (.page 0 1 1 0 0, 507), (.page 0 1 1 0 1, -368), (.page 1 0 0 1 0, -556), (.page 1 0 0 1 1, 444), (.page 1 0 1 0 0, 69), (.page 1 0 1 0 1, -56), (.triples 1 0 1, -56), (.ysym1 0 1 0 1 0 0, 875), (.ysym2 0 1 1 0 1 1, 368), (.ysym2 0 1 1 1 0 0, 632), (.ysym2 1 0 0 0 1 1, 444), (.ysym2 1 0 0 1 0 0, 556), (.ysym1 1 0 1 0 1 1, 1000), (.ysym1 1 0 1 1 0 0, 125)]))

theorem no018 : NoHist [0, 0, 0, 18, 19, 0, 0] := noHist_of_cert [0, 0, 0, 18, 19, 0, 0] (c := cert018) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
