module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 259: degrees 15:1,16:2,17:33,18:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert259 : Cert := (.leaf [(.rho 0, 100), (.wedge 0 1 1 1 0, 43), (.wedge 0 2 0 1 1, -57), (.wedge 0 2 0 2 0, 4), (.wedge 0 2 0 2 1, 4), (.wedge 0 2 1 2 0, 1), (.wedge 0 2 1 2 1, 1), (.wedge 0 3 0 1 0, 50), (.wedge 0 3 0 2 0, -50), (.wedge 2 0 0 1 0, 100), (.wedge 2 0 0 2 0, -3), (.wedge 2 0 0 2 1, -3), (.wedge 2 0 0 3 1, 100), (.page 0 1 1 0 0, -43), (.page 0 1 1 0 1, 57), (.page 0 3 0 0 0, 50), (.page 0 3 0 0 1, -50), (.triples 0 2 2, 1), (.ysym2 0 1 2 1 0 1, 57), (.ysym2 0 2 1 0 1 0, 43), (.ysym1 0 2 2 0 0 0, 3), (.ysym1 0 2 2 0 0 1, 3), (.ysym1 0 2 2 0 1 0, 3), (.ysym1 0 2 2 0 1 1, 3), (.ysym2 0 2 3 0 0 1, 100), (.ysym1 2 0 1 0 0 1, 100), (.ysym1 2 0 3 0 1 0, 100)])

theorem no259 : NoHist [0, 1, 2, 33, 1, 0, 0] := noHist_of_cert [0, 1, 2, 33, 1, 0, 0] (c := cert259) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
