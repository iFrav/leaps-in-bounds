module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 230: degrees 15:1,17:31,18:5. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert230 : Cert := (.leaf [(.rho 0, 3083), (.wedge 0 1 0 1 0, 244), (.wedge 0 2 0 1 1, -864), (.wedge 0 2 1 1 0, 739), (.wedge 1 0 0 1 1, -753), (.wedge 1 0 1 1 1, 777), (.wedge 1 0 0 2 0, -739), (.wedge 1 0 0 2 1, 6155), (.wedge 1 0 1 2 0, 739), (.wedge 1 0 1 2 1, -9043), (.wedge 1 1 0 1 0, 9), (.wedge 1 1 0 1 1, 9), (.wedge 1 1 1 1 0, 161), (.wedge 1 1 1 1 1, -171), (.wedge 1 2 1 0 0, 179), (.wedge 1 2 1 0 1, -328), (.wedge 1 2 0 1 0, -180), (.wedge 1 2 0 1 1, -28), (.wedge 1 2 1 1 0, 189), (.wedge 1 2 1 1 1, 9), (.wedge 2 0 0 1 0, 983), (.wedge 2 0 1 1 0, -739), (.wedge 2 0 0 2 1, 6995), (.wedge 2 1 0 1 0, 180), (.wedge 2 1 1 1 0, -9), (.wedge 2 1 1 1 1, -189), (.wedge 2 2 0 0 1, 119), (.page 0 1 0 0 0, -244), (.page 0 1 0 0 1, 661), (.page 0 1 0 1 0, 739), (.page 0 1 0 1 1, -1439), (.page 0 1 1 0 0, -739), (.page 0 1 1 0 1, 1387), (.page 0 1 1 1 1, -957), (.page 0 2 0 0 1, -6816), (.page 0 2 0 1 1, 8520), (.page 0 2 1 0 1, -5455), (.page 0 2 1 1 1, 10000), (.page 1 1 1 0 0, -152), (.page 1 1 1 0 1, 28), (.page 1 1 1 1 1, 180), (.page 2 0 0 0 1, -119), (.page 2 0 0 1 0, -179), (.page 2 0 0 1 1, 328), (.page 2 0 1 1 0, -179), (.page 2 0 1 1 1, 328), (.triples 1 1 1, 9), (.ysym1 0 1 1 0 0 1, 905), (.ysym2 0 1 1 0 1 0, 739), (.ysym1 0 1 1 0 1 1, 725), (.ysym2 0 1 1 1 0 1, 2164), (.ysym1 0 1 2 0 0 0, 739), (.ysym2 0 1 2 0 0 1, 6816), (.ysym1 0 1 2 0 1 0, 739), (.ysym2 0 1 2 0 1 1, 4716), (.ysym1 0 1 2 1 0 1, 9043), (.ysym2 0 1 2 1 1 0, 739), (.ysym1 0 1 2 1 1 1, 9043), (.ysym2 0 2 1 0 0 0, 983), (.ysym2 0 2 1 0 1 1, 7656), (.ysym1 0 2 1 1 0 0, 739), (.ysym1 0 2 1 1 1 0, 739), (.ysym2 0 2 1 1 1 1, 10000), (.ysym2 0 2 2 0 1 1, 5633), (.ysym1 0 2 2 1 0 1, 179), (.ysym2 1 0 1 0 1 0, 152), (.ysym1 1 0 1 1 1 0, 777), (.ysym1 1 0 1 1 1 1, 957), (.ysym1 1 0 2 0 1 0, 6155), (.ysym1 1 0 2 0 1 1, 6155), (.ysym1 1 0 2 1 0 0, 739), (.ysym1 1 0 2 1 0 1, 739), (.ysym2 1 1 0 1 0 1, 28), (.ysym2 1 1 0 1 1 1, 180), (.ysym1 1 1 1 1 0 1, 180), (.ysym2 1 1 2 1 0 1, 28), (.ysym2 1 1 2 1 1 1, 180), (.ysym1 1 2 0 1 0 0, 179), (.ysym1 1 2 0 1 0 1, 179), (.ysym2 1 2 1 0 1 0, 152), (.ysym1 1 2 1 1 0 0, 189), (.ysym1 1 2 1 1 0 1, 189), (.ysym1 1 2 1 1 1 0, 9), (.ysym1 1 2 1 1 1 1, 189), (.ysym1 2 0 1 0 0 0, 983), (.ysym1 2 0 1 0 0 1, 864), (.ysym2 2 0 1 0 1 1, 328), (.ysym2 2 0 1 1 1 1, 328), (.ysym1 2 0 2 0 1 0, 6816), (.ysym2 2 1 0 1 0 0, 179), (.ysym1 2 1 0 1 0 1, 328), (.ysym2 2 1 0 1 1 0, 179), (.ysym1 2 1 0 1 1 1, 328), (.ysym1 2 1 1 0 0 0, 180), (.ysym1 2 1 1 0 0 1, 180), (.ysym1 2 1 1 0 1 0, 180), (.ysym2 2 1 1 1 0 0, 180), (.ysym2 2 2 0 0 0 1, 119), (.ysym1 2 2 0 0 1 0, 119)])

theorem no230 : NoHist [0, 1, 0, 31, 5, 0, 0] := noHist_of_cert [0, 1, 0, 31, 5, 0, 0] (c := cert230) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
