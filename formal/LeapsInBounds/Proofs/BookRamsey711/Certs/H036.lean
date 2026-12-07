module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 36: degrees 17:26,18:10,20:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert036 : Cert := (.leaf [(.rho 0, 9), (.rho 1, 399), (.wedge 0 0 0 0 0, 29), (.wedge 0 0 0 0 1, -17), (.wedge 0 0 1 0 1, 4), (.wedge 0 0 0 2 0, -6), (.wedge 0 0 1 2 0, 664), (.wedge 0 0 1 2 1, -418), (.wedge 0 1 0 0 0, -6), (.wedge 0 1 0 0 1, -26), (.wedge 0 1 1 0 0, 2), (.wedge 0 1 1 0 1, 24), (.wedge 0 1 0 1 0, -9), (.wedge 0 2 0 0 0, -749), (.wedge 0 2 1 1 1, 1000), (.wedge 1 0 0 0 0, 31), (.wedge 1 0 1 0 0, -2), (.wedge 1 0 1 0 1, -24), (.wedge 1 1 0 0 0, 6), (.wedge 1 1 1 0 0, 4), (.wedge 1 1 0 1 0, -4), (.wedge 1 1 1 1 0, 4), (.wedge 1 1 0 2 0, 6), (.wedge 1 1 1 2 0, -6), (.wedge 1 1 1 2 1, 9), (.wedge 1 2 0 0 0, -235), (.wedge 1 2 0 1 0, 155), (.wedge 2 0 0 0 0, 654), (.wedge 2 0 0 0 1, 282), (.wedge 2 0 1 1 0, -479), (.wedge 2 0 1 1 1, 16), (.wedge 2 1 0 0 0, 266), (.page 0 0 0 0 0, -25), (.page 0 0 0 0 1, 6), (.page 0 0 0 1 1, 22), (.page 0 0 1 0 0, -5), (.page 0 0 1 0 1, 4), (.page 0 2 1 1 0, -251), (.page 0 2 1 1 1, 418), (.page 1 1 0 0 0, 4), (.page 1 1 0 0 1, -6), (.page 1 1 1 0 0, 6), (.page 1 1 1 0 1, -4), (.page 1 2 0 0 0, -164), (.page 1 2 0 0 1, 235), (.page 2 0 0 0 0, 133), (.page 2 0 0 0 1, -266), (.page 2 0 1 0 0, 479), (.page 2 0 1 0 1, -270), (.page 2 0 1 1 0, -16), (.page 2 0 1 1 1, 6), (.triples 0 0 0, 4), (.triples 2 0 0, 6), (.ysym1 0 0 0 0 0 1, 31), (.ysym2 0 0 0 0 1 0, 9), (.ysym2 0 0 1 0 0 1, 6), (.ysym2 0 0 1 0 1 1, 22), (.ysym2 0 0 1 1 0 1, 4), (.ysym2 0 0 2 0 1 1, 22), (.ysym1 0 0 2 1 0 1, 668), (.ysym2 0 0 2 1 1 0, 251), (.ysym2 0 1 0 0 0 0, 25), (.ysym2 0 1 0 0 1 0, 5), (.ysym1 0 1 0 1 0 0, 2), (.ysym1 0 1 0 1 0 1, 24), (.ysym1 0 1 0 1 1 0, 24), (.ysym1 0 1 0 1 1 1, 24), (.ysym2 0 2 0 0 0 0, 31), (.ysym1 0 2 0 1 0 1, 22), (.ysym2 0 2 0 1 1 1, 418), (.ysym1 0 2 1 1 1 0, 749), (.ysym1 1 0 0 0 0 0, 31), (.ysym1 1 0 0 0 0 1, 31), (.ysym1 1 0 0 0 1 1, 22), (.ysym2 1 0 0 1 0 1, 22), (.ysym1 1 0 1 0 0 0, 9), (.ysym1 1 0 1 0 1 0, 9), (.ysym2 1 1 0 0 0 0, 9), (.ysym2 1 1 0 1 0 0, 9), (.ysym1 1 1 1 0 1 0, 9), (.ysym2 1 1 1 1 0 0, 9), (.ysym2 1 1 2 0 0 0, 9), (.ysym1 1 1 2 1 1 0, 9), (.ysym1 2 0 0 0 0 0, 781), (.ysym1 2 0 0 0 1 0, 749), (.ysym2 2 0 0 0 1 1, 276), (.ysym2 2 0 0 1 0 0, 474), (.ysym2 2 0 1 0 0 0, 133), (.ysym1 2 1 0 0 0 0, 399), (.ysym2 2 1 0 0 0 1, 266)])

theorem no036 : NoHist [0, 0, 0, 26, 10, 0, 1] := noHist_of_cert [0, 0, 0, 26, 10, 0, 1] (c := cert036) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
