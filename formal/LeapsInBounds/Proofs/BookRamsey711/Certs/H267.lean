module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 267: degrees 15:2,17:34,18:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert267 : Cert := (.leaf [(.wedge 0 1 0 1 0, -70), (.wedge 0 1 0 1 1, -70), (.wedge 0 1 1 1 0, 100), (.wedge 0 1 1 1 1, 100), (.wedge 1 0 0 1 0, 70), (.wedge 1 0 0 1 1, 70), (.wedge 1 0 1 1 0, -100), (.wedge 1 0 1 1 1, -100), (.wedge 1 1 0 1 0, 1), (.wedge 1 1 0 1 1, 1), (.wedge 1 1 1 1 0, 1), (.wedge 1 1 1 1 1, 1), (.triples 1 1 1, 1), (.ysym1 0 1 1 1 0 0, 100), (.ysym1 0 1 1 1 0 1, 100), (.ysym1 0 1 1 1 1 0, 100), (.ysym1 0 1 1 1 1 1, 100), (.ysym1 1 0 1 0 0 0, 70), (.ysym1 1 0 1 0 0 1, 70), (.ysym1 1 0 1 0 1 0, 70), (.ysym1 1 0 1 0 1 1, 70)])

theorem no267 : NoHist [0, 2, 0, 34, 1, 0, 0] := noHist_of_cert [0, 2, 0, 34, 1, 0, 0] (c := cert267) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
