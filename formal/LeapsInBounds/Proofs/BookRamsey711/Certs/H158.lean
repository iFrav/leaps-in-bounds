module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 158: degrees 16:2,17:34,18:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert158 : Cert := (.leaf [(.rho 2, 100000), (.wedge 0 1 0 1 0, -1331), (.wedge 0 1 1 1 0, 368), (.wedge 0 1 1 1 1, 1699), (.wedge 0 2 0 1 1, -6667), (.wedge 0 2 1 1 1, 6667), (.wedge 1 0 0 1 1, 1331), (.wedge 1 0 1 1 0, -368), (.wedge 1 0 1 1 1, -1699), (.wedge 1 1 0 0 0, 74), (.wedge 1 1 0 1 0, -1229), (.wedge 1 1 0 1 1, 1359), (.wedge 1 1 1 1 0, 28), (.wedge 1 1 1 1 1, 28), (.wedge 1 2 0 0 0, -41961), (.wedge 1 2 0 0 1, 43645), (.wedge 1 2 1 0 0, 29412), (.wedge 1 2 1 0 1, -54500), (.wedge 1 2 0 1 0, 5130), (.wedge 1 2 0 1 1, -8007), (.wedge 1 2 1 1 0, -5762), (.wedge 1 2 1 1 1, 8995), (.wedge 2 0 0 0 0, 48039), (.wedge 2 0 1 0 1, 26078), (.wedge 2 0 0 1 1, 6667), (.wedge 2 1 1 0 0, 11843), (.wedge 2 1 0 1 0, -6387), (.wedge 2 1 1 1 1, 7093), (.page 1 1 0 0 0, 1257), (.page 1 1 0 0 1, -74), (.page 1 1 0 1 1, -1331), (.page 2 0 0 0 0, 41961), (.page 2 0 0 0 1, -51373), (.page 2 0 0 1 0, -6667), (.page 2 0 1 0 1, -6667), (.page 2 0 1 1 0, -29412), (.page 2 0 1 1 1, 63922), (.page 2 1 0 0 1, 14394), (.page 2 1 0 1 0, 41961), (.page 2 1 0 1 1, -43645), (.page 2 1 1 0 0, -41255), (.page 2 1 1 0 1, 42657), (.page 2 1 1 1 1, -16088), (.triples 1 1 1, 28), (.triples 2 0 0, -3333), (.ysym2 0 1 1 0 1 1, 1331), (.ysym1 0 1 1 1 0 0, 368), (.ysym1 0 1 1 1 0 1, 1699), (.ysym1 0 1 1 1 1 0, 1699), (.ysym1 0 1 1 1 1 1, 1699), (.ysym1 0 2 1 1 1 0, 6667), (.ysym1 0 2 1 1 1 1, 6667), (.ysym1 1 0 1 0 0 0, 1331), (.ysym1 1 0 1 0 1 0, 1331), (.ysym1 1 0 1 0 1 1, 1331), (.ysym2 1 0 1 1 0 1, 1331), (.ysym2 1 1 0 0 0 0, 1331), (.ysym1 1 1 1 0 1 0, 1331), (.ysym2 1 1 2 0 0 0, 1257), (.ysym1 1 2 0 0 1 0, 43645), (.ysym1 1 2 0 0 1 1, 43645), (.ysym1 1 2 0 1 0 0, 29412), (.ysym1 1 2 0 1 0 1, 29412), (.ysym1 1 2 1 0 0 0, 6387), (.ysym1 1 2 1 0 0 1, 5056), (.ysym2 1 2 1 0 0 1, 74), (.ysym2 1 2 1 1 0 1, 1331), (.ysym1 1 2 1 1 1 0, 8995), (.ysym1 1 2 1 1 1 1, 8995), (.ysym2 2 0 0 0 1 1, 3333), (.ysym2 2 0 0 1 0 0, 3333), (.ysym2 2 0 1 0 0 0, 41961), (.ysym1 2 0 1 0 0 1, 6667), (.ysym1 2 0 1 0 1 1, 6667), (.ysym2 2 0 1 1 1 1, 70588), (.ysym1 2 1 0 0 0 0, 41961), (.ysym2 2 1 0 0 0 1, 58039), (.ysym1 2 1 0 0 1 0, 41961), (.ysym1 2 1 0 1 0 1, 54500), (.ysym2 2 1 0 1 1 0, 29412), (.ysym1 2 1 0 1 1 1, 54500), (.ysym1 2 1 1 0 0 1, 8007), (.ysym2 2 1 1 0 1 0, 47017), (.ysym1 2 1 1 0 1 1, 8007), (.ysym1 2 1 1 1 0 0, 5762), (.ysym2 2 1 1 1 0 1, 51652), (.ysym1 2 1 1 1 1 0, 7093)])

theorem no158 : NoHist [0, 0, 2, 34, 1, 0, 0] := noHist_of_cert [0, 0, 2, 34, 1, 0, 0] (c := cert158) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
