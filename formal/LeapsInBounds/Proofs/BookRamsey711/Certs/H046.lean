module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 46: degrees 17:29,18:6,19:1,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert046 : Cert := (.leaf [(.wedge 0 0 0 0 0, -1), (.wedge 0 0 0 0 1, -1), (.wedge 0 0 1 0 0, -1), (.wedge 0 0 1 0 1, -1), (.wedge 0 2 0 0 0, -32), (.wedge 0 2 0 0 1, -32), (.wedge 0 2 1 0 0, 22), (.wedge 0 2 1 0 1, 22), (.wedge 0 3 1 0 0, 548), (.wedge 0 3 1 0 1, -599), (.wedge 0 3 1 1 1, 359), (.wedge 0 3 1 2 1, 359), (.wedge 2 0 0 0 0, 32), (.wedge 2 0 0 0 1, 9), (.wedge 2 0 1 0 1, -22), (.wedge 3 0 0 0 0, 96), (.wedge 3 0 1 0 0, 549), (.wedge 3 0 1 0 1, -278), (.wedge 3 0 0 1 1, 904), (.wedge 3 0 1 1 1, 173), (.wedge 3 0 0 2 1, 904), (.wedge 3 0 1 2 1, 173), (.page 0 3 1 1 0, -359), (.page 0 3 1 1 1, 599), (.page 3 0 0 1 0, -904), (.page 3 0 0 1 1, 602), (.page 3 0 1 1 0, -173), (.page 3 0 1 1 1, 375), (.triples 0 0 0, -1), (.triples 3 0 0, 96), (.ysym1 0 2 0 1 0 0, 22), (.ysym1 0 2 0 1 0 1, 22), (.ysym1 0 2 0 1 1 0, 22), (.ysym1 0 2 0 1 1 1, 22), (.ysym1 0 3 0 1 0 0, 548), (.ysym1 0 3 0 1 0 1, 548), (.ysym1 2 0 0 0 0 0, 32), (.ysym1 2 0 0 0 0 1, 32), (.ysym1 2 0 0 0 1 0, 32), (.ysym1 2 0 0 0 1 1, 32), (.ysym2 2 0 0 1 0 0, 22), (.ysym2 2 0 0 1 0 1, 22), (.ysym2 3 0 0 0 1 1, 506), (.ysym2 3 0 0 1 0 0, 1000), (.ysym1 3 0 0 1 0 1, 958)])

theorem no046 : NoHist [0, 0, 0, 29, 6, 1, 1] := noHist_of_cert [0, 0, 0, 29, 6, 1, 1] (c := cert046) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
