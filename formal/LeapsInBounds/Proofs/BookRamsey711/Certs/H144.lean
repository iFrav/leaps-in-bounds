module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 144: degrees 16:2,17:28,18:6,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert144 : Cert := (.leaf [(.rho 3, 10000), (.wedge 0 1 0 1 0, -45), (.wedge 0 1 1 1 0, 49), (.wedge 0 1 1 1 1, 94), (.wedge 0 2 0 1 0, -134), (.wedge 0 2 0 1 1, -134), (.wedge 0 3 0 1 0, -123), (.wedge 0 3 0 1 1, -123), (.wedge 0 3 1 2 1, 312), (.wedge 1 0 0 1 0, 45), (.wedge 1 0 0 1 1, 45), (.wedge 1 0 1 1 0, -94), (.wedge 1 0 1 1 1, -94), (.wedge 1 1 0 1 0, -3), (.wedge 1 1 0 1 1, -3), (.wedge 1 1 1 1 0, -3), (.wedge 1 1 1 1 1, -3), (.wedge 1 2 0 1 0, -139), (.wedge 1 2 0 1 1, -139), (.wedge 1 3 1 0 0, 6250), (.wedge 1 3 0 2 0, 3750), (.wedge 1 3 1 2 1, 6250), (.wedge 2 0 0 1 0, 134), (.wedge 2 0 0 1 1, 134), (.wedge 2 1 0 1 0, 55), (.wedge 2 1 1 1 0, -30), (.wedge 2 1 1 1 1, -84), (.wedge 2 3 0 2 0, 3750), (.wedge 3 0 0 1 0, 123), (.wedge 3 0 0 1 1, 123), (.wedge 3 0 1 2 1, 1974), (.wedge 3 1 1 0 1, -4276), (.wedge 3 1 0 1 0, 1052), (.wedge 3 1 0 1 1, 1052), (.wedge 3 1 1 1 0, 1052), (.wedge 3 1 1 1 1, 1052), (.wedge 3 1 1 2 0, -5938), (.wedge 3 2 0 0 0, 3750), (.wedge 3 2 0 2 1, 312), (.page 3 0 1 1 0, -1974), (.page 3 0 1 1 1, 4276), (.page 3 2 0 0 0, -3750), (.page 3 2 0 1 0, 5938), (.page 3 2 0 1 1, -312), (.triples 1 1 1, -3), (.triples 1 2 1, -84), (.triples 3 1 1, 1052), (.ysym2 0 1 1 0 1 0, 45), (.ysym2 0 1 1 0 1 1, 45), (.ysym1 0 1 1 1 0 0, 94), (.ysym1 0 1 1 1 0 1, 94), (.ysym1 0 1 1 1 1 0, 94), (.ysym1 0 1 1 1 1 1, 94), (.ysym1 0 3 2 1 1 0, 312), (.ysym1 1 0 1 0 0 0, 45), (.ysym1 1 0 1 0 0 1, 45), (.ysym1 1 0 1 0 1 0, 45), (.ysym1 1 0 1 0 1 1, 45), (.ysym1 1 2 1 1 0 0, 84), (.ysym1 1 2 1 1 0 1, 84), (.ysym1 1 2 1 1 1 0, 84), (.ysym1 1 2 1 1 1 1, 84), (.ysym1 1 3 0 1 0 1, 6250), (.ysym1 1 3 2 0 0 0, 3750), (.ysym1 1 3 2 1 1 0, 6250), (.ysym1 2 0 1 0 0 0, 134), (.ysym1 2 0 1 0 0 1, 134), (.ysym1 2 0 1 0 1 0, 134), (.ysym1 2 0 1 0 1 1, 134), (.ysym1 2 1 1 0 0 0, 55), (.ysym1 2 1 1 0 0 1, 55), (.ysym1 2 1 1 0 1 0, 55), (.ysym1 2 1 1 0 1 1, 55), (.ysym2 2 1 1 1 0 0, 55), (.ysym2 2 1 1 1 0 1, 55), (.ysym1 2 3 2 0 0 0, 3750), (.ysym1 3 0 1 0 0 0, 123), (.ysym1 3 0 1 0 0 1, 123), (.ysym1 3 0 1 0 1 0, 123), (.ysym1 3 0 1 0 1 1, 123), (.ysym2 3 0 1 1 1 1, 4276), (.ysym2 3 0 2 1 0 1, 312), (.ysym2 3 1 0 1 1 0, 1974), (.ysym2 3 1 2 0 0 0, 3750), (.ysym2 3 1 2 1 0 1, 312), (.ysym2 3 2 1 0 1 0, 5938)])

theorem no144 : NoHist [0, 0, 2, 28, 6, 0, 1] := noHist_of_cert [0, 0, 2, 28, 6, 0, 1] (c := cert144) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
