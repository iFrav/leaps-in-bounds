module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 65: degrees 17:34,18:3. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert065 : Cert := (.leaf [(.wedge 0 1 1 0 0, 526), (.wedge 0 1 0 1 1, -9474), (.wedge 1 0 0 0 0, 6), (.wedge 1 0 1 0 0, -544), (.wedge 1 0 1 0 1, 6), (.wedge 1 0 0 1 1, 5556), (.wedge 1 0 1 1 0, 3889), (.wedge 1 1 0 1 0, 6667), (.wedge 1 1 1 1 0, -6667), (.wedge 1 1 1 1 1, 6667), (.page 0 1 1 0 0, 724), (.page 0 1 1 0 1, -526), (.page 1 0 0 1 0, -5556), (.page 1 0 0 1 1, 4444), (.page 1 0 1 0 0, 4861), (.page 1 0 1 0 1, -3889), (.triples 1 0 0, 6), (.ysym1 0 1 0 1 0 0, 1250), (.ysym2 0 1 1 0 1 1, 526), (.ysym2 0 1 1 1 0 0, 9474), (.ysym2 1 0 0 0 1 1, 4439), (.ysym2 1 0 0 1 0 0, 5561), (.ysym1 1 0 1 0 1 1, 10000), (.ysym1 1 0 1 1 0 0, 8750), (.ysym1 1 1 1 0 0 1, 6667), (.ysym2 1 1 1 0 1 0, 6667), (.ysym1 1 1 1 1 1 0, 6667)])

theorem no065 : NoHist [0, 0, 0, 34, 3, 0, 0] := noHist_of_cert [0, 0, 0, 34, 3, 0, 0] (c := cert065) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
