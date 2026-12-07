module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 233: degrees 15:1,17:33,18:3. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert233 : Cert := (.leaf [(.rho 0, 7), (.wedge 0 1 0 1 0, 42), (.wedge 0 1 0 1 1, 42), (.wedge 0 1 1 1 0, 71), (.wedge 0 1 1 1 1, 42), (.wedge 0 1 0 2 0, -161), (.wedge 0 2 0 1 1, -972), (.wedge 1 0 0 1 0, 3), (.wedge 1 0 1 1 0, -36), (.wedge 1 0 0 2 0, -4), (.wedge 1 0 0 2 1, 961), (.wedge 1 0 1 2 0, 804), (.wedge 1 1 0 1 0, -1), (.wedge 1 1 0 1 1, -1), (.wedge 1 1 1 1 0, -1), (.wedge 1 1 1 1 1, -1), (.wedge 1 2 0 1 0, -12), (.wedge 1 2 0 1 1, -12), (.wedge 1 2 1 1 0, 14), (.wedge 1 2 1 1 1, 14), (.wedge 2 0 0 1 0, 168), (.wedge 2 0 0 2 1, 800), (.wedge 2 1 0 1 0, 12), (.wedge 2 1 1 1 0, -2), (.wedge 2 1 1 1 1, -14), (.page 0 1 0 0 0, -3), (.page 0 1 0 1 0, 4), (.page 0 1 1 0 1, -28), (.page 0 1 1 1 0, 36), (.page 0 2 0 0 1, -800), (.page 0 2 0 1 1, 1000), (.triples 0 1 1, 42), (.triples 1 1 1, -1), (.ysym2 0 1 1 0 1 0, 7), (.ysym1 0 1 1 1 0 0, 36), (.ysym1 0 1 1 1 1 0, 36), (.ysym1 0 1 2 0 0 0, 4), (.ysym2 0 1 2 0 0 1, 800), (.ysym1 0 1 2 0 1 0, 4), (.ysym2 0 1 2 1 0 0, 804), (.ysym2 0 2 1 0 0 0, 168), (.ysym2 0 2 1 0 1 1, 28), (.ysym1 1 0 1 0 0 0, 3), (.ysym1 1 0 1 0 0 1, 3), (.ysym1 1 0 2 0 1 0, 961), (.ysym1 1 0 2 1 0 0, 804), (.ysym1 1 2 1 1 0 0, 14), (.ysym1 1 2 1 1 0 1, 14), (.ysym1 1 2 1 1 1 0, 14), (.ysym1 1 2 1 1 1 1, 14), (.ysym1 2 0 1 0 0 0, 168), (.ysym1 2 0 1 0 0 1, 168), (.ysym1 2 0 2 0 1 0, 800), (.ysym1 2 1 1 0 0 0, 12), (.ysym1 2 1 1 0 0 1, 12), (.ysym1 2 1 1 0 1 0, 12), (.ysym1 2 1 1 0 1 1, 12), (.ysym2 2 1 1 1 0 0, 12), (.ysym2 2 1 1 1 0 1, 12)])

theorem no233 : NoHist [0, 1, 0, 33, 3, 0, 0] := noHist_of_cert [0, 1, 0, 33, 3, 0, 0] (c := cert233) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
