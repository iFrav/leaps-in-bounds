module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 232: degrees 15:1,17:33,18:1,19:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert232 : Cert := (.leaf [(.wedge 0 3 1 1 0, 100), (.wedge 0 3 1 1 1, 100), (.wedge 3 0 1 1 0, -100), (.wedge 3 0 1 1 1, -100), (.wedge 3 1 0 1 0, 3), (.wedge 3 1 0 1 1, 3), (.wedge 3 1 1 1 0, 3), (.wedge 3 1 1 1 1, 3), (.triples 3 1 1, 3), (.ysym1 0 3 1 1 0 0, 100), (.ysym1 0 3 1 1 0 1, 100), (.ysym1 0 3 1 1 1 0, 100), (.ysym1 0 3 1 1 1 1, 100)])

theorem no232 : NoHist [0, 1, 0, 33, 1, 2, 0] := noHist_of_cert [0, 1, 0, 33, 1, 2, 0] (c := cert232) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
