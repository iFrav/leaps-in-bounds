module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 185: degrees 16:4,17:18,18:15. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert185 : Cert := (.leaf [(.rho 2, 884), (.wedge 0 0 1 2 1, -31), (.wedge 0 2 0 0 1, 31), (.wedge 0 2 1 0 0, 433), (.wedge 0 2 1 0 1, -512), (.wedge 0 2 0 1 1, -24), (.wedge 0 2 0 2 1, -402), (.wedge 0 2 1 2 1, 505), (.wedge 1 2 0 0 0, -55), (.wedge 1 2 1 0 0, 488), (.wedge 1 2 1 0 1, -489), (.wedge 1 2 0 2 1, -434), (.wedge 1 2 1 2 0, -1), (.wedge 1 2 1 2 1, 449), (.wedge 2 0 1 0 1, -59), (.wedge 2 0 0 1 0, 55), (.wedge 2 0 0 2 1, 488), (.wedge 2 0 1 2 0, -55), (.wedge 2 0 1 2 1, -224), (.wedge 2 1 1 0 1, -114), (.wedge 2 2 0 0 1, -62), (.wedge 2 2 1 0 0, 139), (.wedge 2 2 1 0 1, -412), (.wedge 2 2 0 1 0, -23), (.wedge 2 2 0 1 1, -84), (.wedge 2 2 1 1 0, 116), (.wedge 2 2 1 2 0, -357), (.wedge 2 2 1 2 1, 472), (.page 2 0 0 0 1, -31), (.page 2 0 0 1 0, -488), (.page 2 0 0 1 1, 512), (.page 2 0 1 0 0, 55), (.page 2 0 1 1 0, -374), (.page 2 0 1 1 1, 603), (.page 2 2 0 0 0, 23), (.page 2 2 0 0 1, 456), (.page 2 2 0 1 0, 85), (.page 2 2 0 1 1, -365), (.page 2 2 1 0 0, -116), (.page 2 2 1 0 1, 317), (.page 2 2 1 1 0, 1), (.page 2 2 1 1 1, -449), (.triples 2 2 0, 23), (.triples 2 2 2, 23), (.ysym1 0 0 2 1 0 1, 31), (.ysym1 0 2 0 0 1 0, 31), (.ysym2 0 2 0 0 1 1, 31), (.ysym1 0 2 0 1 0 0, 433), (.ysym1 0 2 0 1 0 1, 433), (.ysym2 0 2 0 1 1 1, 31), (.ysym2 0 2 2 0 1 1, 598), (.ysym1 0 2 2 1 0 1, 598), (.ysym1 0 2 2 1 1 0, 505), (.ysym1 0 2 2 1 1 1, 505), (.ysym1 1 2 0 1 0 0, 488), (.ysym1 1 2 0 1 0 1, 488), (.ysym1 1 2 2 1 1 0, 449), (.ysym1 1 2 2 1 1 1, 449), (.ysym2 2 0 0 0 1 1, 512), (.ysym2 2 0 0 1 0 0, 488), (.ysym1 2 0 0 1 0 1, 512), (.ysym1 2 0 0 1 1 1, 544), (.ysym2 2 0 1 0 0 0, 55), (.ysym1 2 0 1 0 0 1, 24), (.ysym1 2 0 1 0 1 1, 24), (.ysym2 2 0 1 0 1 1, 489), (.ysym2 2 0 1 1 0 0, 55), (.ysym2 2 0 1 1 1 1, 603), (.ysym1 2 0 2 0 0 1, 402), (.ysym1 2 0 2 0 1 1, 1000), (.ysym2 2 0 2 1 0 1, 450), (.ysym2 2 0 2 1 1 1, 884), (.ysym1 2 1 0 0 0 0, 55), (.ysym1 2 1 0 0 1 0, 55), (.ysym2 2 1 0 1 0 0, 488), (.ysym1 2 1 0 1 0 1, 489), (.ysym2 2 1 0 1 1 0, 374), (.ysym1 2 1 0 1 1 1, 489), (.ysym1 2 1 2 0 0 1, 434), (.ysym1 2 1 2 0 1 1, 434), (.ysym1 2 1 2 1 0 0, 1), (.ysym2 2 1 2 1 0 1, 449), (.ysym1 2 1 2 1 1 0, 1), (.ysym2 2 1 2 1 1 1, 449), (.ysym2 2 2 0 0 0 1, 434), (.ysym1 2 2 0 1 0 1, 434), (.ysym2 2 2 1 0 0 1, 434), (.ysym2 2 2 1 0 1 0, 1), (.ysym2 2 2 1 1 0 1, 434), (.ysym2 2 2 1 1 1 0, 1), (.ysym1 2 2 2 0 0 1, 434), (.ysym2 2 2 2 0 1 0, 496), (.ysym2 2 2 2 1 0 1, 388), (.ysym1 2 2 2 1 1 0, 450)])

theorem no185 : NoHist [0, 0, 4, 18, 15, 0, 0] := noHist_of_cert [0, 0, 4, 18, 15, 0, 0] (c := cert185) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
