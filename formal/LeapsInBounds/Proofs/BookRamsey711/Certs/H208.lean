module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 208: degrees 16:5,17:32. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert208 : Cert := (.leaf [(.rho 0, 342), (.rho 1, 342), (.wedge 0 0 0 0 0, 162), (.wedge 0 0 1 0 0, -342), (.wedge 0 0 1 0 1, 205), (.wedge 0 0 0 1 0, -180), (.wedge 0 0 1 1 1, -137), (.wedge 0 1 0 0 1, 24872), (.wedge 0 1 1 0 0, 50103), (.wedge 0 1 0 1 0, 4052), (.wedge 0 1 0 1 1, -16923), (.wedge 0 1 1 1 1, 4052), (.wedge 1 0 0 0 0, 190), (.wedge 1 0 1 0 0, -76350), (.wedge 1 0 0 1 1, 23650), (.wedge 1 1 1 0 1, -128), (.wedge 1 1 0 1 0, -62), (.wedge 1 1 0 1 1, -555), (.wedge 1 1 1 1 0, -214), (.page 0 0 0 0 0, -162), (.page 0 0 0 0 1, 180), (.page 0 0 1 1 0, 137), (.page 0 0 1 1 1, -205), (.page 0 1 0 0 0, 152), (.page 0 1 0 1 0, -24872), (.page 0 1 0 1 1, 24682), (.page 0 1 1 0 0, 49897), (.page 0 1 1 0 1, -50103), (.page 0 1 1 1 1, 342), (.page 1 0 0 0 1, -190), (.page 1 0 0 1 0, -23650), (.page 1 0 0 1 1, 26796), (.page 1 1 0 0 0, -152), (.page 1 1 0 1 0, 190), (.page 1 1 1 0 1, 128), (.page 1 1 1 1 1, -214), (.triples 0 1 1, 4052), (.triples 1 1 1, -214), (.ysym1 0 0 0 0 0 1, 342), (.ysym2 0 0 0 0 1 0, 342), (.ysym1 0 0 0 1 1 0, 342), (.ysym2 0 1 0 0 0 0, 342), (.ysym1 0 1 0 0 1 1, 49554), (.ysym1 0 1 0 1 0 0, 100000), (.ysym2 0 1 0 1 1 1, 342), (.ysym1 0 1 1 0 0 0, 152), (.ysym2 0 1 1 0 1 1, 54154), (.ysym2 0 1 1 1 0 0, 45846), (.ysym1 0 1 1 1 1 1, 342), (.ysym1 1 0 0 0 0 0, 190), (.ysym2 1 0 0 0 1 1, 76350), (.ysym2 1 0 0 1 0 0, 23650), (.ysym2 1 0 1 0 0 0, 152), (.ysym1 1 0 1 0 1 1, 50446), (.ysym2 1 0 1 1 1 1, 342), (.ysym2 1 1 0 0 0 1, 190), (.ysym1 1 1 0 0 1 0, 190), (.ysym1 1 1 0 1 0 1, 128), (.ysym1 1 1 1 0 0 1, 152), (.ysym2 1 1 1 1 0 1, 342), (.ysym1 1 1 1 1 1 0, 214)])

theorem no208 : NoHist [0, 0, 5, 32, 0, 0, 0] := noHist_of_cert [0, 0, 5, 32, 0, 0, 0] (c := cert208) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
