module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 120: degrees 16:1,17:34,18:2. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert120 : Cert := (.leaf [(.rho 0, 5000), (.rho 2, 10000), (.wedge 0 1 1 1 0, -160), (.wedge 0 1 0 2 1, 2022), (.wedge 0 1 1 2 0, 818), (.wedge 0 2 0 2 0, 5000), (.wedge 0 2 1 2 0, -5000), (.wedge 0 2 1 2 1, 7000), (.wedge 1 0 0 1 0, 425), (.wedge 1 0 1 1 0, -334), (.wedge 1 0 0 2 0, -4575), (.wedge 1 0 1 2 0, 1666), (.wedge 1 0 1 2 1, -3000), (.wedge 1 1 0 1 0, 1), (.wedge 1 1 0 1 1, 1), (.wedge 1 1 1 1 0, 1), (.wedge 1 1 1 1 1, 1), (.wedge 1 2 0 2 0, 588), (.wedge 1 2 1 2 0, -3824), (.wedge 1 2 1 2 1, 5588), (.wedge 2 0 0 1 0, 2941), (.wedge 2 0 0 2 1, 5000), (.wedge 2 0 1 2 0, 5000), (.wedge 2 2 0 0 0, -6471), (.wedge 2 2 0 0 1, 3333), (.wedge 2 2 1 0 0, 588), (.wedge 2 2 1 0 1, -4152), (.wedge 2 2 0 1 1, -2255), (.wedge 2 2 1 1 1, 260), (.page 0 1 0 0 0, -425), (.page 0 1 0 1 0, 2553), (.page 0 1 0 1 1, -2022), (.page 0 1 1 0 0, -2483), (.page 0 1 1 0 1, 2182), (.page 0 1 1 1 0, 334), (.page 0 2 1 1 0, -2000), (.page 0 2 1 1 1, 3000), (.page 2 0 0 0 0, 2059), (.page 2 0 0 0 1, -2941), (.page 2 2 0 0 0, -588), (.page 2 2 0 1 0, 6078), (.page 2 2 0 1 1, -3333), (.page 2 2 1 0 0, -588), (.page 2 2 1 1 0, 3564), (.page 2 2 1 1 1, -5848), (.triples 1 1 1, 1), (.ysym2 0 1 1 0 1 0, 2978), (.ysym1 0 1 1 1 0 0, 334), (.ysym2 0 1 1 1 0 1, 2022), (.ysym1 0 1 1 1 1 0, 334), (.ysym1 0 1 2 0 0 0, 4575), (.ysym1 0 1 2 0 1 0, 4575), (.ysym1 0 1 2 1 0 1, 3000), (.ysym2 0 1 2 1 1 0, 2000), (.ysym1 0 1 2 1 1 1, 3000), (.ysym2 0 2 1 0 0 0, 5000), (.ysym2 0 2 1 1 1 1, 3000), (.ysym1 0 2 2 0 0 0, 5000), (.ysym2 0 2 2 0 1 1, 5000), (.ysym1 0 2 2 1 1 1, 10000), (.ysym1 1 0 1 0 0 0, 425), (.ysym1 1 0 1 0 0 1, 425), (.ysym1 1 0 2 1 0 0, 1666), (.ysym1 1 0 2 1 0 1, 1666), (.ysym1 1 2 2 0 0 0, 588), (.ysym1 1 2 2 0 0 1, 588), (.ysym1 1 2 2 1 1 0, 5588), (.ysym1 1 2 2 1 1 1, 5588), (.ysym1 2 0 1 0 0 0, 5000), (.ysym2 2 0 2 0 0 0, 7059), (.ysym1 2 0 2 0 1 1, 5000), (.ysym1 2 0 2 1 0 0, 5000), (.ysym2 2 0 2 1 1 1, 10000), (.ysym2 2 1 2 0 0 0, 588), (.ysym2 2 1 2 0 1 0, 588), (.ysym1 2 1 2 1 0 0, 3824), (.ysym2 2 1 2 1 0 1, 5588), (.ysym1 2 1 2 1 1 0, 3824), (.ysym2 2 1 2 1 1 1, 5588), (.ysym2 2 2 0 0 0 1, 2941), (.ysym1 2 2 0 0 1 0, 9412), (.ysym1 2 2 0 1 0 1, 588), (.ysym2 2 2 1 0 1 0, 3824), (.ysym2 2 2 1 1 1 0, 3824)])

theorem no120 : NoHist [0, 0, 1, 34, 2, 0, 0] := noHist_of_cert [0, 0, 1, 34, 2, 0, 0] (c := cert120) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
