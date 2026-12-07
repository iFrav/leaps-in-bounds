module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 12: degrees 17:14,18:23. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert012 : Cert := (.leaf [(.wedge 0 1 0 0 1, 6), (.wedge 0 1 1 0 0, 42), (.wedge 0 1 0 1 0, 5), (.wedge 0 1 1 1 0, -42), (.wedge 0 1 1 1 1, 5), (.wedge 1 0 0 0 1, -50), (.wedge 1 0 0 1 0, -2), (.wedge 1 0 0 1 1, 48), (.wedge 1 0 1 1 0, -2), (.wedge 1 0 1 1 1, -2), (.page 0 1 0 1 0, -6), (.page 0 1 0 1 1, 4), (.page 0 1 1 0 0, 58), (.page 0 1 1 0 1, -42), (.page 1 0 0 1 0, -50), (.page 1 0 0 1 1, 40), (.triples 0 1 1, 5), (.triples 1 0 1, -2), (.ysym1 0 1 0 0 1 1, 10), (.ysym1 0 1 0 1 0 0, 100), (.ysym2 0 1 1 0 1 1, 89), (.ysym2 0 1 1 1 0 0, 11), (.ysym2 1 0 0 1 0 0, 100), (.ysym1 1 0 1 0 1 1, 90)])

theorem no012 : NoHist [0, 0, 0, 14, 23, 0, 0] := noHist_of_cert [0, 0, 0, 14, 23, 0, 0] (c := cert012) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
