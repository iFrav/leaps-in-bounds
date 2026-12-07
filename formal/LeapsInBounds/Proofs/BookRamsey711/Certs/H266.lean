module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 266: degrees 15:2,17:32,18:3. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert266 : Cert := (.leaf [(.wedge 0 2 0 1 0, -50), (.wedge 0 2 0 1 1, -50), (.wedge 0 2 1 1 0, 100), (.wedge 0 2 1 1 1, 100), (.wedge 2 0 0 1 0, 50), (.wedge 2 0 0 1 1, 50), (.wedge 2 0 1 1 0, -100), (.wedge 2 0 1 1 1, -100), (.wedge 2 1 0 1 0, 2), (.wedge 2 1 0 1 1, 2), (.wedge 2 1 1 1 0, 2), (.wedge 2 1 1 1 1, 2), (.triples 2 1 1, 2), (.ysym1 0 2 1 1 0 0, 100), (.ysym1 0 2 1 1 0 1, 100), (.ysym1 0 2 1 1 1 0, 100), (.ysym1 0 2 1 1 1 1, 100), (.ysym1 2 0 1 0 0 0, 50), (.ysym1 2 0 1 0 0 1, 50), (.ysym1 2 0 1 0 1 0, 50), (.ysym1 2 0 1 0 1 1, 50)])

theorem no266 : NoHist [0, 2, 0, 32, 3, 0, 0] := noHist_of_cert [0, 2, 0, 32, 3, 0, 0] (c := cert266) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
