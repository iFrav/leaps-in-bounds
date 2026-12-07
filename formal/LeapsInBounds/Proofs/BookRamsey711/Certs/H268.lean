module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 268: degrees 15:2,16:1,17:34. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert268 : Cert := (.leaf [(.wedge 0 2 0 2 0, -62), (.wedge 0 2 0 2 1, -62), (.wedge 0 2 1 2 0, 100), (.wedge 0 2 1 2 1, 100), (.wedge 2 0 0 2 0, 62), (.wedge 2 0 0 2 1, 62), (.wedge 2 0 1 2 0, -100), (.wedge 2 0 1 2 1, -100), (.wedge 2 2 0 2 0, 1), (.wedge 2 2 0 2 1, 1), (.wedge 2 2 1 2 0, 1), (.wedge 2 2 1 2 1, 1), (.triples 2 2 2, 1), (.ysym1 0 2 2 1 0 0, 100), (.ysym1 0 2 2 1 0 1, 100), (.ysym1 0 2 2 1 1 0, 100), (.ysym1 0 2 2 1 1 1, 100), (.ysym1 2 0 2 0 0 0, 62), (.ysym1 2 0 2 0 0 1, 62), (.ysym1 2 0 2 0 1 0, 62), (.ysym1 2 0 2 0 1 1, 62)])

theorem no268 : NoHist [0, 2, 1, 34, 0, 0, 0] := noHist_of_cert [0, 2, 1, 34, 0, 0, 0] (c := cert268) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
