module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 59: degrees 17:33,18:1,19:3. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert059 : Cert := (.leaf [(.rho 0, 633), (.wedge 0 0 0 0 0, 617), (.wedge 0 0 0 0 1, -336), (.wedge 0 0 1 0 1, -336), (.wedge 0 0 0 2 0, -371), (.wedge 0 0 1 2 0, -354), (.wedge 0 1 0 0 0, -371), (.wedge 0 1 0 0 1, -354), (.wedge 0 1 1 0 0, 173), (.wedge 0 1 1 0 1, 173), (.wedge 0 2 0 0 0, -22), (.wedge 0 2 0 0 1, -22), (.wedge 0 2 1 0 0, 191), (.wedge 0 2 1 0 1, 191), (.wedge 1 0 0 0 0, 978), (.wedge 1 0 1 0 0, -173), (.wedge 1 0 1 0 1, -518), (.wedge 2 0 0 0 0, 1000), (.wedge 2 0 1 0 0, -170), (.wedge 2 0 1 0 1, -536), (.page 0 0 0 0 0, -607), (.page 0 0 0 0 1, 371), (.page 0 0 0 1 1, 345), (.page 0 0 1 0 0, -624), (.page 0 0 1 0 1, 354), (.page 0 0 1 1 1, 345), (.triples 0 0 0, 9), (.ysym1 0 0 0 0 0 1, 978), (.ysym2 0 0 0 0 1 0, 633), (.ysym1 0 0 0 1 0 1, 345), (.ysym2 0 0 1 0 0 1, 371), (.ysym2 0 0 1 0 1 1, 345), (.ysym2 0 0 1 1 0 1, 354), (.ysym2 0 0 1 1 1 1, 345), (.ysym2 0 0 2 0 1 1, 345), (.ysym2 0 0 2 1 1 1, 345), (.ysym2 0 1 0 0 0 0, 607), (.ysym2 0 1 0 0 1 0, 624), (.ysym1 0 1 0 1 0 0, 173), (.ysym1 0 1 0 1 0 1, 518), (.ysym1 0 1 0 1 1 0, 173), (.ysym1 0 1 0 1 1 1, 518), (.ysym2 0 2 0 0 0 0, 978), (.ysym2 0 2 0 0 1 0, 978), (.ysym1 0 2 0 1 0 0, 191), (.ysym1 0 2 0 1 0 1, 536), (.ysym1 0 2 0 1 1 0, 191), (.ysym1 0 2 0 1 1 1, 536), (.ysym1 1 0 0 0 0 0, 978), (.ysym1 1 0 0 0 0 1, 978), (.ysym1 2 0 0 0 0 0, 1000), (.ysym1 2 0 0 0 0 1, 1000), (.ysym1 2 0 0 0 1 0, 22), (.ysym1 2 0 0 0 1 1, 22), (.ysym2 2 0 0 1 0 0, 22), (.ysym2 2 0 0 1 0 1, 22)])

theorem no059 : NoHist [0, 0, 0, 33, 1, 3, 0] := noHist_of_cert [0, 0, 0, 33, 1, 3, 0] (c := cert059) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
