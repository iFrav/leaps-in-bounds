module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 215: degrees 15:1,17:15,18:21. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert215 : Cert := (.leaf [(.rho 2, 511), (.wedge 0 1 0 2 0, -98), (.wedge 0 2 0 2 1, -118), (.wedge 0 2 1 2 1, 402), (.wedge 1 0 0 2 1, 98), (.wedge 1 2 1 0 0, 315), (.wedge 1 2 1 0 1, -577), (.wedge 1 2 0 2 0, 35), (.wedge 1 2 0 2 1, -73), (.wedge 1 2 1 2 0, -230), (.wedge 1 2 1 2 1, 281), (.wedge 2 0 0 1 0, 98), (.wedge 2 0 0 2 1, 406), (.wedge 2 0 1 2 1, -469), (.wedge 2 1 0 0 1, -48), (.wedge 2 1 1 0 0, 31), (.wedge 2 1 0 2 1, 25), (.wedge 2 1 1 2 0, -27), (.wedge 2 1 1 2 1, 50), (.wedge 2 2 0 0 1, -189), (.wedge 2 2 1 0 0, 7), (.wedge 2 2 1 0 1, -173), (.wedge 2 2 0 1 0, -43), (.wedge 2 2 0 2 1, -290), (.wedge 2 2 1 2 1, 338), (.page 0 2 1 0 0, 108), (.page 0 2 1 0 1, -98), (.page 2 0 0 0 1, -98), (.page 2 0 0 1 0, -406), (.page 2 0 0 1 1, 594), (.page 2 0 1 1 0, -315), (.page 2 0 1 1 1, 577), (.page 2 1 0 1 0, -60), (.page 2 1 0 1 1, 48), (.page 2 1 1 0 0, 60), (.page 2 1 1 0 1, -48), (.page 2 2 0 0 0, 7), (.page 2 2 0 0 1, 116), (.page 2 2 0 1 0, 197), (.page 2 2 0 1 1, -205), (.page 2 2 1 1 0, 180), (.page 2 2 1 1 1, -330), (.triples 2 2 0, 7), (.triples 2 2 2, 7), (.ysym2 0 1 2 0 1 1, 98), (.ysym2 0 2 1 0 0 0, 98), (.ysym1 0 2 1 1 0 0, 108), (.ysym2 0 2 2 0 1 1, 882), (.ysym2 0 2 2 1 0 0, 108), (.ysym1 0 2 2 1 0 1, 783), (.ysym1 0 2 2 1 1 0, 402), (.ysym1 0 2 2 1 1 1, 402), (.ysym1 1 0 2 0 1 0, 98), (.ysym1 1 0 2 0 1 1, 98), (.ysym1 1 2 0 1 0 0, 315), (.ysym1 1 2 0 1 0 1, 315), (.ysym1 1 2 2 0 0 0, 35), (.ysym1 1 2 2 0 0 1, 35), (.ysym1 1 2 2 1 1 0, 281), (.ysym1 1 2 2 1 1 1, 281), (.ysym1 2 0 1 0 0 0, 98), (.ysym2 2 0 1 0 1 1, 594), (.ysym2 2 0 1 1 0 0, 108), (.ysym2 2 0 1 1 1 1, 577), (.ysym1 2 0 2 0 0 1, 10), (.ysym1 2 0 2 0 1 1, 1000), (.ysym2 2 0 2 1 0 1, 402), (.ysym2 2 0 2 1 1 1, 511), (.ysym2 2 1 0 1 0 0, 406), (.ysym1 2 1 0 1 0 1, 577), (.ysym2 2 1 0 1 1 0, 315), (.ysym1 2 1 0 1 1 1, 577), (.ysym2 2 1 1 0 1 1, 48), (.ysym2 2 1 1 1 0 0, 60), (.ysym2 2 1 2 0 0 0, 35), (.ysym1 2 1 2 0 0 1, 73), (.ysym1 2 1 2 0 1 1, 73), (.ysym1 2 1 2 1 0 0, 230), (.ysym2 2 1 2 1 0 1, 205), (.ysym1 2 1 2 1 1 0, 230), (.ysym2 2 1 2 1 1 1, 330), (.ysym2 2 2 0 0 0 1, 108), (.ysym2 2 2 1 0 0 1, 73), (.ysym2 2 2 1 0 1 0, 197), (.ysym2 2 2 1 1 1 0, 180), (.ysym1 2 2 2 0 0 1, 108), (.ysym2 2 2 2 0 1 0, 7), (.ysym2 2 2 2 1 0 1, 503), (.ysym1 2 2 2 1 1 0, 511)])

theorem no215 : NoHist [0, 1, 0, 15, 21, 0, 0] := noHist_of_cert [0, 1, 0, 15, 21, 0, 0] (c := cert215) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
