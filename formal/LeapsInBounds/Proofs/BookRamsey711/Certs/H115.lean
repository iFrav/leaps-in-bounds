module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 115: degrees 16:1,17:33,19:3. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert115 : Cert := (.leaf [(.wedge 0 1 0 1 0, -50), (.wedge 0 1 1 1 0, 3), (.wedge 0 1 1 1 1, 53), (.wedge 0 2 1 1 0, 100), (.wedge 0 2 1 1 1, 100), (.wedge 1 0 0 1 0, 50), (.wedge 1 0 0 1 1, 50), (.wedge 1 0 1 1 0, -53), (.wedge 1 0 1 1 1, -53), (.wedge 1 1 0 1 0, 1), (.wedge 1 1 0 1 1, 1), (.wedge 1 1 1 1 0, 1), (.wedge 1 1 1 1 1, 1), (.wedge 1 2 0 1 0, -59), (.wedge 1 2 0 1 1, -59), (.wedge 1 2 1 1 0, 44), (.wedge 1 2 1 1 1, 44), (.wedge 2 0 1 1 0, -100), (.wedge 2 0 1 1 1, -100), (.wedge 2 1 0 1 0, 59), (.wedge 2 1 0 1 1, 16), (.wedge 2 1 1 1 1, -44), (.triples 1 1 1, 1), (.ysym2 0 1 1 0 1 0, 50), (.ysym2 0 1 1 0 1 1, 50), (.ysym1 0 1 1 1 0 0, 53), (.ysym1 0 1 1 1 0 1, 53), (.ysym1 0 1 1 1 1 0, 53), (.ysym1 0 1 1 1 1 1, 53), (.ysym1 0 2 1 1 0 0, 100), (.ysym1 0 2 1 1 0 1, 100), (.ysym1 0 2 1 1 1 0, 100), (.ysym1 0 2 1 1 1 1, 100), (.ysym1 1 0 1 0 0 0, 50), (.ysym1 1 0 1 0 0 1, 50), (.ysym1 1 0 1 0 1 0, 50), (.ysym1 1 0 1 0 1 1, 50), (.ysym1 1 2 1 1 0 0, 44), (.ysym1 1 2 1 1 0 1, 44), (.ysym1 1 2 1 1 1 0, 44), (.ysym1 1 2 1 1 1 1, 44), (.ysym1 2 1 1 0 0 0, 59), (.ysym1 2 1 1 0 0 1, 59), (.ysym1 2 1 1 0 1 0, 59), (.ysym1 2 1 1 0 1 1, 59), (.ysym2 2 1 1 1 0 0, 44), (.ysym2 2 1 1 1 0 1, 44)])

theorem no115 : NoHist [0, 0, 1, 33, 0, 3, 0] := noHist_of_cert [0, 0, 1, 33, 0, 3, 0] (c := cert115) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
