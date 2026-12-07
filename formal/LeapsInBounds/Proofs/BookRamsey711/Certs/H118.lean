module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 118: degrees 16:1,17:34,19:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert118 : Cert := (.leaf [(.wedge 1 1 0 1 0, 3), (.wedge 1 1 0 1 1, 3), (.wedge 1 1 1 1 0, 3), (.wedge 1 1 1 1 1, 3), (.wedge 1 2 0 1 0, -1000), (.wedge 1 2 0 1 1, -1000), (.wedge 1 2 1 1 0, 889), (.wedge 1 2 1 1 1, 889), (.wedge 2 1 0 1 0, 1000), (.wedge 2 1 0 1 1, 111), (.wedge 2 1 1 1 1, -889), (.triples 1 1 1, 3), (.ysym1 1 2 1 1 0 0, 889), (.ysym1 1 2 1 1 0 1, 889), (.ysym1 1 2 1 1 1 0, 889), (.ysym1 1 2 1 1 1 1, 889), (.ysym1 2 1 1 0 0 0, 1000), (.ysym1 2 1 1 0 0 1, 1000), (.ysym1 2 1 1 0 1 0, 1000), (.ysym1 2 1 1 0 1 1, 1000), (.ysym2 2 1 1 1 0 0, 889), (.ysym2 2 1 1 1 0 1, 889)])

theorem no118 : NoHist [0, 0, 1, 34, 0, 2, 0] := noHist_of_cert [0, 0, 1, 34, 0, 2, 0] (c := cert118) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
