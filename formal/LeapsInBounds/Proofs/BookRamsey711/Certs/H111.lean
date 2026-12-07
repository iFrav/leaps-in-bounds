module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 111: degrees 16:1,17:32,19:4. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert111 : Cert := (.leaf [(.wedge 1 1 0 1 0, 1), (.wedge 1 1 0 1 1, 1), (.wedge 1 1 1 1 0, 1), (.wedge 1 1 1 1 1, 1), (.wedge 1 2 0 1 0, -100), (.wedge 1 2 0 1 1, -100), (.wedge 1 2 1 1 0, 88), (.wedge 1 2 1 1 1, 88), (.wedge 2 1 0 1 0, 100), (.wedge 2 1 0 1 1, 12), (.wedge 2 1 1 1 1, -88), (.triples 1 1 1, 1), (.ysym1 1 2 1 1 0 0, 88), (.ysym1 1 2 1 1 0 1, 88), (.ysym1 1 2 1 1 1 0, 88), (.ysym1 1 2 1 1 1 1, 88), (.ysym1 2 1 1 0 0 0, 100), (.ysym1 2 1 1 0 0 1, 100), (.ysym1 2 1 1 0 1 0, 100), (.ysym1 2 1 1 0 1 1, 100), (.ysym2 2 1 1 1 0 0, 88), (.ysym2 2 1 1 1 0 1, 88)])

theorem no111 : NoHist [0, 0, 1, 32, 0, 4, 0] := noHist_of_cert [0, 0, 1, 32, 0, 4, 0] (c := cert111) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
