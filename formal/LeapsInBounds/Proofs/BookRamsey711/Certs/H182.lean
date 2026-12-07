module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 182: degrees 16:3,17:33,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert182 : Cert := (.leaf [(.rho 2, 36), (.wedge 0 1 0 1 0, -14), (.wedge 0 1 1 1 0, 3), (.wedge 0 1 1 1 1, 13), (.wedge 0 2 1 1 1, 199), (.wedge 1 0 0 1 0, 10), (.wedge 1 0 0 1 1, 12), (.wedge 1 0 1 1 0, -13), (.wedge 1 0 1 1 1, -13), (.wedge 1 1 0 0 0, 2), (.wedge 1 1 0 1 0, -2), (.wedge 1 1 1 1 1, -1), (.wedge 1 1 1 2 0, -2), (.wedge 1 2 0 0 1, 814), (.wedge 1 2 1 0 0, 829), (.wedge 1 2 0 1 1, -22), (.wedge 1 2 1 1 1, 36), (.wedge 2 0 1 1 0, -1000), (.wedge 2 0 1 1 1, -175), (.wedge 2 1 0 1 0, 57), (.wedge 2 1 0 1 1, 94), (.wedge 2 1 1 1 0, 26), (.wedge 2 1 1 1 1, 47), (.page 1 1 0 0 0, 2), (.page 1 1 0 0 1, -2), (.page 1 1 1 0 0, 2), (.page 1 1 1 0 1, -2), (.page 2 0 1 0 0, 1000), (.page 2 0 1 1 0, -667), (.page 2 1 0 0 1, 23), (.page 2 1 0 1 1, -13), (.page 2 1 1 1 0, 12), (.page 2 1 1 1 1, -24), (.triples 1 1 1, -1), (.triples 2 1 1, 59), (.ysym2 0 1 1 0 1 0, 10), (.ysym2 0 1 1 0 1 1, 10), (.ysym1 0 1 1 1 0 0, 13), (.ysym1 0 1 1 1 0 1, 13), (.ysym1 0 1 1 1 1 0, 13), (.ysym1 0 1 1 1 1 1, 13), (.ysym1 0 2 1 1 1 0, 199), (.ysym1 0 2 1 1 1 1, 199), (.ysym1 1 0 1 0 0 0, 14), (.ysym1 1 0 1 0 0 1, 10), (.ysym1 1 0 1 0 1 0, 14), (.ysym1 1 0 1 0 1 1, 10), (.ysym2 1 0 1 0 1 1, 2), (.ysym2 1 1 0 0 0 0, 4), (.ysym2 1 1 0 1 0 0, 2), (.ysym1 1 1 1 0 1 0, 4), (.ysym2 1 1 1 0 1 1, 1), (.ysym2 1 1 1 1 0 0, 3), (.ysym2 1 1 2 0 0 0, 2), (.ysym1 1 1 2 1 1 0, 4), (.ysym1 1 2 0 0 1 1, 814), (.ysym1 1 2 0 1 0 1, 829), (.ysym1 1 2 1 0 0 0, 2), (.ysym2 1 2 1 0 0 1, 2), (.ysym1 1 2 1 1 1 0, 33), (.ysym2 1 2 1 1 1 0, 4), (.ysym1 1 2 1 1 1 1, 36), (.ysym2 2 0 1 1 1 1, 24), (.ysym2 2 1 0 0 1 1, 801), (.ysym2 2 1 0 1 1 0, 842), (.ysym1 2 1 1 0 0 1, 22), (.ysym1 2 1 1 0 1 0, 2), (.ysym2 2 1 1 0 1 0, 33), (.ysym1 2 1 1 0 1 1, 22)])

theorem no182 : NoHist [0, 0, 3, 33, 0, 1, 0] := noHist_of_cert [0, 0, 3, 33, 0, 1, 0] (c := cert182) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
