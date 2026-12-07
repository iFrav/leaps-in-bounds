module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 249: degrees 15:1,16:1,17:33,18:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert249 : Cert := (.leaf [(.rho 0, 8824), (.wedge 0 1 1 2 1, -3782), (.wedge 0 1 1 3 1, 5042), (.wedge 0 2 1 1 0, 588), (.wedge 0 2 0 2 0, 257), (.wedge 0 2 0 2 1, 257), (.wedge 0 2 1 2 0, 239), (.wedge 0 2 1 2 1, 239), (.wedge 0 2 0 3 0, -5531), (.wedge 0 3 0 1 0, 4469), (.wedge 0 3 0 3 1, 625), (.wedge 2 0 1 1 0, -311), (.wedge 2 0 1 1 1, 8235), (.wedge 2 0 0 2 0, -18), (.wedge 2 0 0 2 1, -18), (.wedge 2 0 0 3 1, 10000), (.wedge 2 1 1 0 1, 221), (.wedge 2 1 0 2 1, 277), (.wedge 2 1 1 2 1, -368), (.wedge 2 2 0 2 0, -4), (.wedge 2 2 0 2 1, -4), (.wedge 2 2 1 2 0, -4), (.wedge 2 2 1 2 1, -4), (.wedge 2 3 1 1 0, 56), (.wedge 2 3 1 2 0, 7), (.wedge 2 3 1 2 1, 7), (.wedge 3 0 0 1 0, 625), (.wedge 3 0 0 2 0, 625), (.wedge 3 0 0 3 1, 4469), (.wedge 3 2 1 1 0, 221), (.wedge 3 2 1 1 1, -368), (.wedge 3 2 1 2 0, -7), (.wedge 3 2 1 2 1, -7), (.page 0 1 1 1 0, 3782), (.page 0 1 1 1 1, -5042), (.page 0 3 0 0 0, 4469), (.page 0 3 0 0 1, -4469), (.page 2 1 0 1 0, -277), (.page 2 1 0 1 1, 311), (.page 2 1 1 1 0, -221), (.page 2 1 1 1 1, 368), (.page 3 0 0 0 0, 438), (.page 3 0 0 0 1, -625), (.triples 0 2 2, 239), (.triples 2 2 2, -4), (.ysym1 0 2 1 1 0 0, 588), (.ysym2 0 2 1 1 1 1, 8235), (.ysym1 0 2 2 0 0 0, 18), (.ysym1 0 2 2 0 0 1, 18), (.ysym1 0 2 2 0 1 0, 18), (.ysym1 0 2 2 0 1 1, 18), (.ysym2 0 2 3 0 0 1, 4469), (.ysym2 0 3 2 0 0 0, 5531), (.ysym1 0 3 3 0 1 0, 625), (.ysym1 1 0 2 1 1 1, 588), (.ysym2 1 2 0 1 1 1, 588), (.ysym2 1 2 2 0 1 1, 588), (.ysym1 1 2 2 1 0 1, 588), (.ysym2 2 0 1 1 0 0, 277), (.ysym1 2 0 1 1 1 1, 8235), (.ysym1 2 0 3 0 1 0, 10000), (.ysym2 2 1 0 0 1 1, 311), (.ysym1 2 1 0 1 1 1, 588), (.ysym1 2 1 2 0 1 1, 588), (.ysym2 2 1 3 0 1 1, 311), (.ysym2 2 1 3 1 1 1, 368), (.ysym2 2 3 1 1 0 0, 277), (.ysym1 2 3 1 1 0 1, 368), (.ysym2 2 3 1 1 1 0, 221), (.ysym1 2 3 1 1 1 1, 368), (.ysym1 2 3 2 1 0 0, 7), (.ysym1 2 3 2 1 0 1, 7), (.ysym1 2 3 2 1 1 0, 7), (.ysym1 2 3 2 1 1 1, 7), (.ysym1 3 0 2 0 0 0, 1062), (.ysym1 3 0 3 0 1 0, 4469), (.ysym1 3 2 1 1 0 0, 221), (.ysym1 3 2 1 1 0 1, 221)])

theorem no249 : NoHist [0, 1, 1, 33, 2, 0, 0] := noHist_of_cert [0, 1, 1, 33, 2, 0, 0] (c := cert249) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
