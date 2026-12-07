module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 224: degrees 15:1,17:27,18:9. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert224 : Cert := (.leaf [(.rho 0, 1000), (.wedge 0 1 0 1 0, 23), (.wedge 0 1 1 1 1, -43), (.wedge 0 1 0 2 1, 20), (.wedge 1 0 0 1 0, 81), (.wedge 1 0 0 1 1, -8), (.wedge 1 0 1 1 0, -106), (.wedge 1 0 1 1 1, 25), (.wedge 1 0 0 2 0, -508), (.wedge 1 0 0 2 1, 389), (.wedge 1 0 1 2 0, 462), (.wedge 1 0 1 2 1, -389), (.wedge 1 1 1 1 0, 15), (.wedge 1 1 1 1 1, -18), (.wedge 1 1 1 2 0, -1), (.wedge 1 2 0 1 0, -16), (.wedge 1 2 1 1 0, 22), (.wedge 1 2 1 1 1, 5), (.wedge 2 0 0 1 0, 131), (.wedge 2 0 1 1 0, -142), (.wedge 2 0 0 2 0, -480), (.wedge 2 0 0 2 1, 389), (.wedge 2 0 1 2 0, 469), (.wedge 2 0 1 2 1, -389), (.wedge 2 1 0 1 0, 21), (.wedge 2 1 0 1 1, 3), (.wedge 2 1 1 1 1, -18), (.page 0 1 0 0 0, -104), (.page 0 1 0 1 0, 487), (.page 0 1 0 1 1, -409), (.page 0 1 1 0 0, -462), (.page 0 1 1 0 1, 389), (.page 0 1 1 1 0, 149), (.page 0 2 0 0 0, 480), (.page 0 2 0 0 1, -389), (.page 0 2 0 1 0, -131), (.page 0 2 1 0 0, 142), (.page 0 2 1 1 0, -469), (.page 0 2 1 1 1, 389), (.page 1 1 1 0 0, -15), (.page 1 1 1 0 1, 3), (.page 1 1 1 1 1, 18), (.triples 1 2 1, 1), (.triples 2 1 1, 3), (.ysym1 0 1 1 0 0 1, 23), (.ysym2 0 1 1 0 1 0, 568), (.ysym1 0 1 1 0 1 1, 5), (.ysym1 0 1 1 1 0 0, 106), (.ysym2 0 1 1 1 0 1, 414), (.ysym1 0 1 1 1 1 0, 106), (.ysym1 0 1 2 0 0 0, 508), (.ysym2 0 1 2 0 0 1, 389), (.ysym1 0 1 2 0 1 0, 508), (.ysym1 0 1 2 1 0 1, 389), (.ysym2 0 1 2 1 1 0, 611), (.ysym1 0 1 2 1 1 1, 389), (.ysym2 0 2 1 0 0 0, 611), (.ysym1 0 2 1 1 0 0, 142), (.ysym1 0 2 1 1 1 0, 142), (.ysym2 0 2 1 1 1 1, 389), (.ysym1 0 2 2 0 0 0, 480), (.ysym1 0 2 2 0 1 0, 480), (.ysym2 0 2 2 0 1 1, 389), (.ysym2 0 2 2 1 0 0, 611), (.ysym1 0 2 2 1 0 1, 389), (.ysym1 0 2 2 1 1 1, 389), (.ysym1 1 0 1 0 0 0, 81), (.ysym1 1 0 1 0 0 1, 81), (.ysym2 1 0 1 0 1 0, 15), (.ysym1 1 0 1 1 1 0, 25), (.ysym1 1 0 1 1 1 1, 43), (.ysym1 1 0 2 0 1 0, 389), (.ysym1 1 0 2 0 1 1, 389), (.ysym1 1 0 2 1 0 0, 462), (.ysym1 1 0 2 1 0 1, 462), (.ysym2 1 1 0 1 0 1, 3), (.ysym2 1 1 0 1 1 1, 18), (.ysym1 1 1 1 1 0 1, 18), (.ysym2 1 1 2 1 0 1, 1), (.ysym2 1 1 2 1 1 1, 18), (.ysym2 1 2 1 0 1 0, 16), (.ysym1 1 2 1 1 0 0, 21), (.ysym1 1 2 1 1 0 1, 21), (.ysym1 1 2 1 1 1 0, 3), (.ysym1 1 2 1 1 1 1, 21), (.ysym1 2 0 1 0 0 0, 131), (.ysym1 2 0 1 0 0 1, 131), (.ysym1 2 0 2 0 1 0, 389), (.ysym1 2 0 2 0 1 1, 389), (.ysym1 2 0 2 1 0 0, 469), (.ysym1 2 0 2 1 0 1, 469), (.ysym1 2 1 1 0 0 0, 18), (.ysym1 2 1 1 0 0 1, 18), (.ysym1 2 1 1 0 1 0, 18), (.ysym2 2 1 1 1 0 0, 18)])

theorem no224 : NoHist [0, 1, 0, 27, 9, 0, 0] := noHist_of_cert [0, 1, 0, 27, 9, 0, 0] (c := cert224) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
