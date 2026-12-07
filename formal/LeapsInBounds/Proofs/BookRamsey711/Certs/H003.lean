module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 3: degrees 17:6,18:31. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert003 : Cert := (.leaf [(.rho 0, 34), (.rho 1, 34), (.wedge 0 0 0 0 0, 15), (.wedge 0 0 0 0 1, -34), (.wedge 0 0 1 0 1, 22), (.wedge 0 0 0 1 0, -19), (.wedge 0 0 1 1 1, -13), (.wedge 0 1 0 0 1, 2935), (.wedge 0 1 1 0 0, 4221), (.wedge 0 1 0 1 0, 397), (.wedge 0 1 0 1 1, -2049), (.wedge 0 1 1 1 1, 397), (.wedge 1 0 0 0 0, 20), (.wedge 1 0 1 0 0, -7216), (.wedge 1 0 0 1 1, 2784), (.wedge 1 0 1 1 1, -12), (.wedge 1 1 0 1 0, -8), (.wedge 1 1 0 1 1, -22), (.wedge 1 1 1 1 0, -57), (.page 0 0 0 0 0, -15), (.page 0 0 0 0 1, 19), (.page 0 0 1 1 0, 13), (.page 0 0 1 1 1, -22), (.page 0 1 0 0 0, 14), (.page 0 1 0 1 0, -2935), (.page 0 1 0 1 1, 2040), (.page 0 1 1 0 0, 5779), (.page 0 1 1 0 1, -4221), (.page 0 1 1 1 1, 34), (.page 1 0 0 0 1, -20), (.page 1 0 0 1 0, -2784), (.page 1 0 0 1 1, 2241), (.page 1 1 0 0 0, -14), (.page 1 1 0 1 0, 20), (.page 1 1 1 0 1, 12), (.page 1 1 1 1 1, -22), (.triples 0 1 1, 397), (.triples 1 1 1, -22), (.ysym1 0 0 0 0 0 1, 34), (.ysym2 0 0 0 1 0 1, 34), (.ysym1 0 0 0 1 1 0, 34), (.ysym2 0 1 0 0 0 0, 34), (.ysym1 0 1 0 0 1 1, 4975), (.ysym1 0 1 0 1 0 0, 10000), (.ysym2 0 1 0 1 1 1, 34), (.ysym1 0 1 1 0 0 0, 14), (.ysym2 0 1 1 0 1 1, 4619), (.ysym2 0 1 1 1 0 0, 5381), (.ysym1 0 1 1 1 1 1, 34), (.ysym1 1 0 0 0 0 0, 20), (.ysym2 1 0 0 0 1 1, 7216), (.ysym2 1 0 0 1 0 0, 2784), (.ysym2 1 0 1 0 0 0, 14), (.ysym1 1 0 1 0 1 1, 5025), (.ysym2 1 0 1 1 1 1, 22), (.ysym2 1 1 0 0 0 1, 20), (.ysym1 1 1 0 0 1 0, 20), (.ysym1 1 1 0 1 0 1, 12), (.ysym2 1 1 0 1 1 0, 12), (.ysym1 1 1 1 0 0 1, 14), (.ysym2 1 1 1 0 1 0, 34), (.ysym1 1 1 1 1 1 0, 22)])

theorem no003 : NoHist [0, 0, 0, 6, 31, 0, 0] := noHist_of_cert [0, 0, 0, 6, 31, 0, 0] (c := cert003) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
