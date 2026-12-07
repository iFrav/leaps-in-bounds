module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 250: degrees 15:1,16:1,17:34,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert250 : Cert := (.leaf [(.wedge 0 2 0 2 0, -700), (.wedge 0 2 1 2 0, 300), (.wedge 0 2 1 2 1, 1000), (.wedge 2 0 0 2 0, 700), (.wedge 2 0 0 2 1, 700), (.wedge 2 0 1 2 0, -1000), (.wedge 2 0 1 2 1, -1000), (.wedge 2 2 0 2 0, 5), (.wedge 2 2 0 2 1, 5), (.wedge 2 2 1 2 0, 5), (.wedge 2 2 1 2 1, 5), (.wedge 2 3 0 2 0, -850), (.wedge 2 3 0 2 1, -850), (.wedge 2 3 1 2 0, 850), (.wedge 2 3 1 2 1, 850), (.wedge 3 2 0 2 0, 850), (.wedge 3 2 0 2 1, 850), (.wedge 3 2 1 2 0, -850), (.wedge 3 2 1 2 1, -850), (.triples 2 2 2, 5), (.ysym2 0 2 2 0 1 0, 700), (.ysym2 0 2 2 0 1 1, 700), (.ysym1 0 2 2 1 0 0, 1000), (.ysym1 0 2 2 1 0 1, 1000), (.ysym1 0 2 2 1 1 0, 1000), (.ysym1 0 2 2 1 1 1, 1000), (.ysym1 2 0 2 0 0 0, 700), (.ysym1 2 0 2 0 0 1, 700), (.ysym1 2 0 2 0 1 0, 700), (.ysym1 2 0 2 0 1 1, 700), (.ysym1 2 3 2 1 0 0, 850), (.ysym1 2 3 2 1 0 1, 850), (.ysym1 2 3 2 1 1 0, 850), (.ysym1 2 3 2 1 1 1, 850), (.ysym1 3 2 2 0 0 0, 850), (.ysym1 3 2 2 0 0 1, 850), (.ysym1 3 2 2 0 1 0, 850), (.ysym1 3 2 2 0 1 1, 850)])

theorem no250 : NoHist [0, 1, 1, 34, 0, 1, 0] := noHist_of_cert [0, 1, 1, 34, 0, 1, 0] (c := cert250) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
