module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 184: degrees 16:4,17:16,18:17. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert184 : Cert := (.leaf [(.rho 2, 907), (.wedge 0 0 1 2 0, 9), (.wedge 0 2 1 0 0, 464), (.wedge 0 2 1 0 1, -507), (.wedge 0 2 0 1 1, -18), (.wedge 0 2 0 2 1, -424), (.wedge 0 2 1 2 1, 501), (.wedge 1 2 0 0 0, -27), (.wedge 1 2 1 0 0, 491), (.wedge 1 2 1 0 1, -480), (.wedge 1 2 0 2 1, -433), (.wedge 1 2 1 2 0, -20), (.wedge 1 2 1 2 1, 454), (.wedge 2 0 1 0 1, -107), (.wedge 2 0 1 1 1, -134), (.wedge 2 0 0 2 1, 491), (.wedge 2 0 1 2 0, -27), (.wedge 2 0 1 2 1, -643), (.wedge 2 1 0 0 0, 27), (.wedge 2 2 0 0 1, -86), (.wedge 2 2 1 0 0, 144), (.wedge 2 2 0 1 0, -18), (.wedge 2 2 0 1 1, -84), (.wedge 2 2 1 1 0, 126), (.wedge 2 2 1 2 0, -376), (.wedge 2 2 1 2 1, 472), (.page 2 0 0 0 1, -9), (.page 2 0 0 1 0, -491), (.page 2 0 0 1 1, 498), (.page 2 0 1 0 0, 27), (.page 2 0 1 1 0, -357), (.page 2 0 1 1 1, 614), (.page 2 2 0 0 0, 18), (.page 2 2 0 0 1, 451), (.page 2 2 0 1 0, 104), (.page 2 2 0 1 1, -370), (.page 2 2 1 0 0, -126), (.page 2 2 1 0 1, 308), (.page 2 2 1 1 0, 20), (.page 2 2 1 1 1, -454), (.triples 2 2 0, 18), (.triples 2 2 2, 18), (.ysym2 0 0 2 1 0 0, 9), (.ysym1 0 0 2 1 0 1, 9), (.ysym2 0 0 2 1 1 0, 9), (.ysym1 0 2 0 0 1 0, 9), (.ysym1 0 2 0 1 0 0, 464), (.ysym1 0 2 0 1 0 1, 464), (.ysym1 0 2 2 1 1 0, 501), (.ysym1 0 2 2 1 1 1, 501), (.ysym1 1 2 0 1 0 0, 491), (.ysym1 1 2 0 1 0 1, 491), (.ysym1 1 2 2 1 1 0, 454), (.ysym1 1 2 2 1 1 1, 454), (.ysym2 2 0 0 0 1 1, 498), (.ysym2 2 0 0 1 0 0, 491), (.ysym1 2 0 0 1 0 1, 498), (.ysym1 2 0 0 1 1 1, 507), (.ysym1 2 0 1 0 0 1, 18), (.ysym1 2 0 1 0 1 1, 18), (.ysym2 2 0 1 0 1 1, 480), (.ysym2 2 0 1 1 0 0, 27), (.ysym2 2 0 1 1 1 1, 480), (.ysym1 2 0 2 0 0 1, 424), (.ysym1 2 0 2 0 1 1, 424), (.ysym2 2 0 2 0 1 1, 565), (.ysym2 2 0 2 1 0 1, 474), (.ysym2 2 0 2 1 1 1, 472), (.ysym1 2 1 0 0 0 0, 27), (.ysym2 2 1 0 0 0 1, 27), (.ysym1 2 1 0 0 1 0, 27), (.ysym2 2 1 0 1 0 0, 491), (.ysym1 2 1 0 1 0 1, 480), (.ysym2 2 1 0 1 1 0, 491), (.ysym1 2 1 0 1 1 1, 480), (.ysym1 2 1 2 0 0 1, 433), (.ysym1 2 1 2 0 1 1, 433), (.ysym1 2 1 2 1 0 0, 20), (.ysym2 2 1 2 1 0 1, 454), (.ysym1 2 1 2 1 1 0, 20), (.ysym2 2 1 2 1 1 1, 454), (.ysym2 2 2 0 0 0 1, 433), (.ysym1 2 2 0 1 0 1, 998), (.ysym2 2 2 0 1 1 0, 1000), (.ysym2 2 2 1 0 0 1, 433), (.ysym2 2 2 1 0 1 0, 20), (.ysym2 2 2 1 1 0 1, 433), (.ysym2 2 2 1 1 1 0, 20), (.ysym1 2 2 2 0 0 1, 433), (.ysym2 2 2 2 0 1 0, 520), (.ysym2 2 2 2 1 0 1, 388), (.ysym1 2 2 2 1 1 0, 474)])

theorem no184 : NoHist [0, 0, 4, 16, 17, 0, 0] := noHist_of_cert [0, 0, 4, 16, 17, 0, 0] (c := cert184) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
