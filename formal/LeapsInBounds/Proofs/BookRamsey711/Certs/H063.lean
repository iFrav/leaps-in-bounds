module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 63: degrees 17:34,18:1,19:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert063 : Cert := (.leaf [(.wedge 0 0 0 0 0, 1), (.wedge 0 0 0 0 1, 1), (.wedge 0 0 1 0 0, 1), (.wedge 0 0 1 0 1, 1), (.wedge 0 2 0 0 0, -100), (.wedge 0 2 0 0 1, -100), (.wedge 0 2 1 0 0, 79), (.wedge 0 2 1 0 1, 79), (.wedge 2 0 0 0 0, 100), (.wedge 2 0 0 0 1, 21), (.wedge 2 0 1 0 1, -79), (.triples 0 0 0, 1), (.ysym1 0 2 0 1 0 0, 79), (.ysym1 0 2 0 1 0 1, 79), (.ysym1 0 2 0 1 1 0, 79), (.ysym1 0 2 0 1 1 1, 79), (.ysym1 2 0 0 0 0 0, 100), (.ysym1 2 0 0 0 0 1, 100), (.ysym1 2 0 0 0 1 0, 100), (.ysym1 2 0 0 0 1 1, 100), (.ysym2 2 0 0 1 0 0, 79), (.ysym2 2 0 0 1 0 1, 79)])

theorem no063 : NoHist [0, 0, 0, 34, 1, 2, 0] := noHist_of_cert [0, 0, 0, 34, 1, 2, 0] (c := cert063) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
