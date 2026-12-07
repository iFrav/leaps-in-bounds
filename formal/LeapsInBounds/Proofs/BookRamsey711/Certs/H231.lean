module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 231: degrees 15:1,17:32,18:3,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert231 : Cert := (.leaf [(.wedge 0 1 0 1 0, 3), (.wedge 0 1 0 1 1, 3), (.wedge 0 1 1 1 0, 3), (.wedge 0 1 1 1 1, 3), (.wedge 0 3 0 1 0, -100), (.wedge 0 3 0 1 1, -100), (.wedge 3 0 0 1 0, 100), (.wedge 3 0 0 1 1, 100), (.triples 0 1 1, 3), (.ysym1 3 0 1 0 0 0, 100), (.ysym1 3 0 1 0 0 1, 100), (.ysym1 3 0 1 0 1 0, 100), (.ysym1 3 0 1 0 1 1, 100)])

theorem no231 : NoHist [0, 1, 0, 32, 3, 1, 0] := noHist_of_cert [0, 1, 0, 32, 3, 1, 0] (c := cert231) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
