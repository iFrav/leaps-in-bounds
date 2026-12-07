module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 15: degrees 17:16,18:21. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert015 : Cert := (.leaf [(.wedge 0 1 1 0 0, 421), (.wedge 0 1 0 1 0, 52), (.wedge 0 1 1 1 0, -474), (.wedge 0 1 1 1 1, 52), (.wedge 1 0 1 0 0, -444), (.wedge 1 0 0 1 0, -22), (.wedge 1 0 0 1 1, 534), (.wedge 1 0 1 1 0, -22), (.wedge 1 0 1 1 1, -22), (.page 0 1 1 0 0, 579), (.page 0 1 1 0 1, -421), (.page 1 0 0 1 0, -556), (.page 1 0 0 1 1, 444), (.triples 0 1 1, 52), (.triples 1 0 1, -22), (.ysym1 0 1 0 1 0 0, 1000), (.ysym2 0 1 1 0 1 1, 948), (.ysym2 0 1 1 1 0 0, 52), (.ysym2 1 0 0 0 1 1, 444), (.ysym2 1 0 0 1 0 0, 556), (.ysym1 1 0 1 0 1 1, 1000)])

theorem no015 : NoHist [0, 0, 0, 16, 21, 0, 0] := noHist_of_cert [0, 0, 0, 16, 21, 0, 0] (c := cert015) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
