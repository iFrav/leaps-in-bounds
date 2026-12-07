module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 61: degrees 17:33,18:3,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert061 : Cert := (.leaf [(.rho 2, 937), (.wedge 0 2 1 0 0, 18), (.wedge 0 2 1 0 1, -87), (.wedge 0 2 1 1 1, 1000), (.wedge 2 0 0 0 0, 18), (.wedge 2 0 1 0 0, 115), (.wedge 2 0 0 1 1, 97), (.wedge 2 1 0 0 1, -592), (.wedge 2 1 0 1 1, 345), (.page 0 2 1 1 0, -52), (.page 0 2 1 1 1, 87), (.page 2 0 0 1 0, -97), (.page 2 0 0 1 1, 70), (.page 2 0 1 0 1, -11), (.page 2 0 1 1 1, 18), (.page 2 1 0 1 0, 592), (.page 2 1 0 1 1, -345), (.triples 2 0 0, 18), (.ysym1 0 2 0 1 0 0, 18), (.ysym1 0 2 0 1 0 1, 18), (.ysym1 0 2 1 1 1 0, 948), (.ysym2 2 0 0 0 1 1, 53), (.ysym2 2 0 0 1 0 0, 115), (.ysym1 2 0 0 1 0 1, 139), (.ysym2 2 0 1 1 0 1, 937)])

theorem no061 : NoHist [0, 0, 0, 33, 3, 1, 0] := noHist_of_cert [0, 0, 0, 33, 3, 1, 0] (c := cert061) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
