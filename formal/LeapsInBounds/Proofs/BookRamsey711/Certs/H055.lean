module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 55: degrees 17:32,18:1,19:4. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert055 : Cert := (.leaf [(.wedge 0 0 0 0 0, 1), (.wedge 0 0 0 0 1, 1), (.wedge 0 0 1 0 0, 1), (.wedge 0 0 1 0 1, 1), (.wedge 0 2 0 0 0, -100), (.wedge 0 2 0 0 1, -100), (.wedge 0 2 1 0 0, 78), (.wedge 0 2 1 0 1, 78), (.wedge 2 0 0 0 0, 100), (.wedge 2 0 0 0 1, 22), (.wedge 2 0 1 0 1, -78), (.triples 0 0 0, 1), (.ysym1 0 2 0 1 0 0, 78), (.ysym1 0 2 0 1 0 1, 78), (.ysym1 0 2 0 1 1 0, 78), (.ysym1 0 2 0 1 1 1, 78), (.ysym1 2 0 0 0 0 0, 100), (.ysym1 2 0 0 0 0 1, 100), (.ysym1 2 0 0 0 1 0, 100), (.ysym1 2 0 0 0 1 1, 100), (.ysym2 2 0 0 1 0 0, 78), (.ysym2 2 0 0 1 0 1, 78)])

theorem no055 : NoHist [0, 0, 0, 32, 1, 4, 0] := noHist_of_cert [0, 0, 0, 32, 1, 4, 0] (c := cert055) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
