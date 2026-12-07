module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 32: degrees 17:24,18:13. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert032 : Cert := (.split 0 22 (.leaf [(.wedge 0 1 1 0 0, 3684), (.wedge 0 1 1 1 0, -6316), (.wedge 1 0 0 0 0, 217), (.wedge 1 0 0 0 1, -3454), (.wedge 1 0 1 0 1, 217), (.wedge 1 0 0 1 1, 5556), (.wedge 1 0 1 1 0, 556), (.page 0 1 1 0 0, 5066), (.page 0 1 1 0 1, -3684), (.page 1 0 0 1 0, -5556), (.page 1 0 0 1 1, 4444), (.page 1 0 1 0 0, 694), (.page 1 0 1 0 1, -556), (.triples 1 0 0, 217), (.ysym1 0 1 0 1 0 0, 8750), (.ysym2 0 1 1 0 1 1, 10000), (.ysym2 1 0 0 0 1 1, 773), (.ysym2 1 0 0 1 0 0, 9227), (.ysym1 1 0 1 0 1 1, 10000), (.ysym1 1 0 1 1 0 0, 1250)]) (.leaf [(.wedge 0 1 0 0 0, -462), (.wedge 0 1 0 0 1, 163), (.wedge 0 1 1 0 0, 2334), (.wedge 0 1 1 0 1, -462), (.wedge 0 1 1 1 0, -7204), (.wedge 1 0 1 0 0, -3542), (.wedge 1 0 0 1 1, 5312), (.wedge 1 0 1 1 0, 1771), (.page 0 1 0 1 0, -625), (.page 0 1 0 1 1, 438), (.page 0 1 1 0 0, 3845), (.page 0 1 1 0 1, -2796), (.page 1 0 0 1 0, -5312), (.page 1 0 0 1 1, 4250), (.page 1 0 1 0 0, 2214), (.page 1 0 1 0 1, -1771), (.triples 0 1 0, -462), (.ysym1 0 1 0 0 1 1, 1063), (.ysym1 0 1 0 1 0 0, 6641), (.ysym2 0 1 1 0 1 1, 10000), (.ysym2 0 1 1 1 0 0, 625), (.ysym2 1 0 0 0 1 1, 5312), (.ysym2 1 0 0 1 0 0, 5312), (.ysym1 1 0 1 0 1 1, 9562), (.ysym1 1 0 1 1 0 0, 3984)]))

theorem no032 : NoHist [0, 0, 0, 24, 13, 0, 0] := noHist_of_cert [0, 0, 0, 24, 13, 0, 0] (c := cert032) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
