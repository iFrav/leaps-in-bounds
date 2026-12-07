module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 248: degrees 15:1,16:1,17:33,19:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert248 : Cert := (.leaf [(.wedge 0 3 1 2 0, 100), (.wedge 0 3 1 2 1, 100), (.wedge 3 0 1 2 0, -100), (.wedge 3 0 1 2 1, -100), (.wedge 3 2 0 2 0, 3), (.wedge 3 2 0 2 1, 3), (.wedge 3 2 1 2 0, 3), (.wedge 3 2 1 2 1, 3), (.triples 3 2 2, 3), (.ysym1 0 3 2 1 0 0, 100), (.ysym1 0 3 2 1 0 1, 100), (.ysym1 0 3 2 1 1 0, 100), (.ysym1 0 3 2 1 1 1, 100)])

theorem no248 : NoHist [0, 1, 1, 33, 0, 2, 0] := noHist_of_cert [0, 1, 1, 33, 0, 2, 0] (c := cert248) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
