module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 79: degrees 16:1,17:16,18:20. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert079 : Cert := (.leaf [(.rho 2, 8124), (.wedge 0 2 0 1 0, -2033), (.wedge 0 2 0 2 1, -2937), (.wedge 0 2 1 2 1, 5640), (.wedge 1 0 0 2 1, 2033), (.wedge 1 2 1 0 0, 2652), (.wedge 1 2 1 0 1, -4863), (.wedge 1 2 0 2 0, 307), (.wedge 1 2 0 2 1, -2178), (.wedge 1 2 1 2 0, -3094), (.wedge 1 2 1 2 1, 5030), (.wedge 2 0 0 1 0, 2033), (.wedge 2 0 0 1 1, 177), (.wedge 2 0 0 2 1, 4209), (.wedge 2 0 1 2 1, -5193), (.wedge 2 1 0 0 1, -1104), (.wedge 2 1 0 2 1, 1073), (.wedge 2 1 1 2 0, -716), (.wedge 2 1 1 2 1, 227), (.wedge 2 2 0 0 1, -2377), (.wedge 2 2 1 0 0, 53), (.wedge 2 2 0 1 0, -360), (.wedge 2 2 0 2 1, -4809), (.wedge 2 2 1 2 1, 5310), (.page 0 2 1 0 0, 2485), (.page 0 2 1 0 1, -2033), (.page 2 0 0 0 1, -2033), (.page 2 0 0 1 0, -4209), (.page 2 0 0 1 1, 5791), (.page 2 0 1 1 0, -2652), (.page 2 0 1 1 1, 4863), (.page 2 1 0 1 0, -1380), (.page 2 1 0 1 1, 1104), (.page 2 1 1 0 0, 1380), (.page 2 1 1 0 1, -1104), (.page 2 2 0 0 0, 53), (.page 2 2 0 0 1, 2538), (.page 2 2 0 1 0, 2430), (.page 2 2 0 1 1, -3209), (.page 2 2 1 1 0, 2867), (.page 2 2 1 1 1, -5257), (.triples 2 2 0, 53), (.triples 2 2 2, 53), (.ysym2 0 1 2 0 0 1, 2033), (.ysym2 0 1 2 0 1 1, 2033), (.ysym1 0 2 1 1 0 0, 2485), (.ysym2 0 2 2 0 1 1, 7063), (.ysym2 0 2 2 1 0 0, 2485), (.ysym1 0 2 2 1 0 1, 5030), (.ysym1 0 2 2 1 1 0, 5640), (.ysym1 0 2 2 1 1 1, 5640), (.ysym1 1 0 2 0 1 0, 2033), (.ysym1 1 0 2 0 1 1, 2033), (.ysym1 1 2 0 1 0 0, 2652), (.ysym1 1 2 0 1 0 1, 2652), (.ysym1 1 2 2 0 0 0, 307), (.ysym1 1 2 2 0 0 1, 307), (.ysym1 1 2 2 1 1 0, 5030), (.ysym1 1 2 2 1 1 1, 5030), (.ysym1 2 0 1 0 0 0, 2033), (.ysym2 2 0 1 0 1 1, 5967), (.ysym2 2 0 1 1 0 0, 2485), (.ysym2 2 0 1 1 1 1, 4863), (.ysym1 2 0 2 0 0 1, 452), (.ysym1 2 0 2 0 1 1, 10000), (.ysym2 2 0 2 1 0 1, 5640), (.ysym2 2 0 2 1 1 1, 5310), (.ysym2 2 1 0 1 0 0, 4033), (.ysym1 2 1 0 1 0 1, 4863), (.ysym2 2 1 0 1 1 0, 2652), (.ysym1 2 1 0 1 1 1, 4863), (.ysym2 2 1 1 0 1 1, 1104), (.ysym2 2 1 1 1 0 0, 1380), (.ysym2 2 1 2 0 0 0, 307), (.ysym1 2 1 2 0 0 1, 2178), (.ysym1 2 1 2 0 1 1, 2178), (.ysym1 2 1 2 1 0 0, 3094), (.ysym2 2 1 2 1 0 1, 3209), (.ysym1 2 1 2 1 1 0, 3094), (.ysym2 2 1 2 1 1 1, 5257), (.ysym2 2 2 0 0 0 1, 2485), (.ysym2 2 2 0 1 1 0, 2815), (.ysym2 2 2 1 0 0 1, 2178), (.ysym2 2 2 1 0 1 0, 2430), (.ysym2 2 2 1 1 1 0, 2867), (.ysym1 2 2 2 0 0 1, 2485), (.ysym2 2 2 2 0 1 0, 53), (.ysym2 2 2 2 1 0 1, 8071), (.ysym1 2 2 2 1 1 0, 8124)])

theorem no079 : NoHist [0, 0, 1, 16, 20, 0, 0] := noHist_of_cert [0, 0, 1, 16, 20, 0, 0] (c := cert079) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
