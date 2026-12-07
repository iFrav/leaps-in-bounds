module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 5: degrees 17:8,18:29. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert005 : Cert := (.leaf [(.rho 0, 60), (.rho 1, 60), (.wedge 0 0 0 0 0, 27), (.wedge 0 0 1 0 0, -60), (.wedge 0 0 1 0 1, 38), (.wedge 0 1 0 0 0, -34), (.wedge 0 1 0 0 1, 2332), (.wedge 0 1 1 0 0, 4230), (.wedge 0 1 1 0 1, -23), (.wedge 0 1 0 1 0, 422), (.wedge 0 1 0 1 1, -2595), (.wedge 0 1 1 1 1, 422), (.wedge 1 0 0 0 0, 36), (.wedge 1 0 1 0 0, -6647), (.wedge 1 0 0 1 1, 3353), (.wedge 1 0 1 1 1, -21), (.wedge 1 1 0 1 0, -14), (.wedge 1 1 0 1 1, -100), (.wedge 1 1 1 1 0, -39), (.page 0 0 0 0 0, -27), (.page 0 0 0 0 1, 34), (.page 0 0 1 1 0, 23), (.page 0 0 1 1 1, -38), (.page 0 1 0 0 0, 25), (.page 0 1 0 1 0, -2332), (.page 0 1 0 1 1, 1607), (.page 0 1 1 0 0, 5770), (.page 0 1 1 0 1, -4230), (.page 0 1 1 1 1, 60), (.page 1 0 0 0 1, -36), (.page 1 0 0 1 0, -3353), (.page 1 0 0 1 1, 2708), (.page 1 1 0 0 0, -25), (.page 1 1 0 1 0, 36), (.page 1 1 1 0 1, 21), (.page 1 1 1 1 1, -39), (.triples 0 1 1, 422), (.triples 1 1 1, -39), (.ysym1 0 0 0 0 0 1, 60), (.ysym2 0 0 0 0 1 0, 60), (.ysym1 0 0 0 1 1 0, 60), (.ysym2 0 0 1 0 0 1, 34), (.ysym2 0 0 1 1 1 0, 23), (.ysym2 0 1 0 0 0 0, 27), (.ysym1 0 1 0 0 1 1, 3939), (.ysym1 0 1 0 1 0 0, 10000), (.ysym2 0 1 0 1 1 1, 38), (.ysym1 0 1 1 0 0 0, 25), (.ysym2 0 1 1 0 1 1, 4652), (.ysym2 0 1 1 1 0 0, 5348), (.ysym1 0 1 1 1 1 1, 60), (.ysym1 1 0 0 0 0 0, 36), (.ysym2 1 0 0 0 1 1, 6647), (.ysym2 1 0 0 1 0 0, 3353), (.ysym2 1 0 1 0 0 0, 25), (.ysym1 1 0 1 0 1 1, 6061), (.ysym2 1 0 1 1 1 1, 39), (.ysym2 1 1 0 0 0 1, 36), (.ysym1 1 1 0 0 1 0, 36), (.ysym1 1 1 0 1 0 1, 21), (.ysym2 1 1 0 1 1 0, 21), (.ysym1 1 1 1 0 0 1, 25), (.ysym2 1 1 1 1 0 1, 60), (.ysym1 1 1 1 1 1 0, 39)])

theorem no005 : NoHist [0, 0, 0, 8, 29, 0, 0] := noHist_of_cert [0, 0, 0, 8, 29, 0, 0] (c := cert005) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
