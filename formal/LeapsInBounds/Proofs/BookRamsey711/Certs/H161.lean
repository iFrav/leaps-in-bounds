module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 161: degrees 16:3,17:16,18:18. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert161 : Cert := (.leaf [(.rho 2, 1000), (.wedge 0 1 0 2 0, -122), (.wedge 0 1 0 2 1, -67), (.wedge 0 2 1 0 0, 286), (.wedge 0 2 1 0 1, -647), (.wedge 0 2 0 1 1, -22), (.wedge 0 2 0 2 1, -248), (.wedge 0 2 1 2 0, -67), (.wedge 0 2 1 2 1, 652), (.wedge 1 0 0 2 1, 122), (.wedge 1 2 1 0 0, 411), (.wedge 1 2 1 0 1, -467), (.wedge 1 2 0 2 1, -348), (.wedge 1 2 1 2 0, -158), (.wedge 1 2 1 2 1, 494), (.wedge 2 0 0 0 0, 21), (.wedge 2 0 0 1 0, 122), (.wedge 2 0 0 2 1, 411), (.wedge 2 0 1 2 1, -711), (.wedge 2 1 1 0 1, -101), (.wedge 2 1 0 2 1, 144), (.wedge 2 1 1 2 0, -91), (.wedge 2 2 0 0 1, -234), (.wedge 2 2 1 0 0, 159), (.wedge 2 2 0 1 0, -15), (.wedge 2 2 0 2 1, -423), (.wedge 2 2 1 2 1, 509), (.page 0 2 1 0 0, 67), (.page 0 2 1 0 1, -55), (.page 2 0 0 0 1, -100), (.page 2 0 0 1 0, -411), (.page 2 0 0 1 1, 489), (.page 2 0 1 1 0, -310), (.page 2 0 1 1 1, 568), (.page 2 2 0 0 0, 15), (.page 2 2 0 0 1, 363), (.page 2 2 0 1 0, 249), (.page 2 2 0 1 1, -403), (.page 2 2 1 0 0, -144), (.page 2 2 1 0 1, 204), (.page 2 2 1 1 0, 158), (.page 2 2 1 1 1, -494), (.triples 2 0 0, -79), (.triples 2 2 0, 15), (.triples 2 2 2, 15), (.ysym2 0 1 2 0 1 1, 55), (.ysym1 0 2 0 1 0 0, 253), (.ysym1 0 2 0 1 0 1, 231), (.ysym2 0 2 1 0 0 0, 122), (.ysym2 0 2 1 1 0 0, 67), (.ysym2 0 2 2 0 1 1, 652), (.ysym1 0 2 2 1 0 1, 530), (.ysym1 0 2 2 1 1 0, 652), (.ysym1 0 2 2 1 1 1, 652), (.ysym1 1 0 2 0 1 0, 122), (.ysym1 1 0 2 0 1 1, 122), (.ysym1 1 2 0 1 0 0, 411), (.ysym1 1 2 0 1 0 1, 411), (.ysym1 1 2 2 1 1 0, 494), (.ysym1 1 2 2 1 1 1, 494), (.ysym2 2 0 0 0 1 1, 568), (.ysym2 2 0 0 1 0 0, 332), (.ysym1 2 0 0 1 0 1, 647), (.ysym1 2 0 0 1 1 1, 647), (.ysym1 2 0 1 0 0 0, 122), (.ysym1 2 0 1 0 0 1, 22), (.ysym1 2 0 1 0 1 1, 22), (.ysym2 2 0 1 0 1 1, 467), (.ysym2 2 0 1 1 1 1, 568), (.ysym1 2 0 2 0 0 1, 248), (.ysym1 2 0 2 0 1 1, 900), (.ysym2 2 0 2 1 0 1, 652), (.ysym2 2 0 2 1 1 1, 509), (.ysym2 2 1 0 1 0 0, 411), (.ysym1 2 1 0 1 0 1, 467), (.ysym2 2 1 0 1 1 0, 310), (.ysym1 2 1 0 1 1 1, 467), (.ysym1 2 1 2 0 0 1, 348), (.ysym2 2 1 2 0 1 0, 144), (.ysym1 2 1 2 0 1 1, 348), (.ysym1 2 1 2 1 0 0, 158), (.ysym2 2 1 2 1 0 1, 403), (.ysym1 2 1 2 1 1 0, 158), (.ysym2 2 1 2 1 1 1, 494), (.ysym2 2 2 0 0 0 1, 348), (.ysym1 2 2 0 1 0 1, 348), (.ysym2 2 2 0 1 1 0, 491), (.ysym2 2 2 1 0 0 1, 348), (.ysym2 2 2 1 0 1 0, 249), (.ysym2 2 2 1 1 0 1, 204), (.ysym2 2 2 1 1 1 0, 158), (.ysym1 2 2 2 0 0 1, 348), (.ysym2 2 2 2 0 1 0, 159), (.ysym2 2 2 2 1 0 1, 841), (.ysym1 2 2 2 1 1 0, 652)])

theorem no161 : NoHist [0, 0, 3, 16, 18, 0, 0] := noHist_of_cert [0, 0, 3, 16, 18, 0, 0] (c := cert161) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
