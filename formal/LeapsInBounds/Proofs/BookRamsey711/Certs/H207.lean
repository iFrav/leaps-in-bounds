module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 207: degrees 16:5,17:31,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert207 : Cert := (.leaf [(.rho 0, 182), (.rho 2, 818), (.wedge 0 1 0 0 0, 86), (.wedge 0 1 1 0 1, 109), (.wedge 0 1 0 1 0, -180), (.wedge 0 1 0 1 1, 238), (.wedge 0 1 1 1 1, -73), (.wedge 0 2 0 1 1, -305), (.wedge 0 2 1 1 1, 927), (.wedge 1 0 0 0 1, -182), (.wedge 1 0 0 1 1, -28), (.wedge 1 1 0 0 0, 42), (.wedge 1 1 0 1 0, -224), (.wedge 1 1 0 1 1, 391), (.wedge 1 1 1 1 1, -182), (.wedge 1 1 0 2 0, 280), (.wedge 1 1 1 2 0, -112), (.wedge 1 1 1 2 1, 322), (.wedge 1 2 1 0 1, -307), (.wedge 1 2 0 1 1, -314), (.wedge 1 2 1 1 1, 7), (.wedge 2 0 1 0 1, -210), (.wedge 2 0 0 1 0, 3), (.wedge 2 0 0 1 1, 254), (.wedge 2 0 1 1 0, -529), (.wedge 2 1 0 1 0, -111), (.wedge 2 1 0 1 1, 172), (.wedge 2 1 1 1 1, 86), (.page 0 1 0 0 0, -86), (.page 0 1 0 0 1, 96), (.page 0 1 1 1 0, 73), (.page 0 1 1 1 1, -109), (.page 0 2 0 0 0, 86), (.page 0 2 0 0 1, -96), (.page 1 1 0 0 0, 224), (.page 1 1 0 0 1, -280), (.page 1 1 1 0 0, 112), (.page 1 1 1 0 1, -210), (.page 1 1 1 1 1, 182), (.page 2 0 0 0 0, 303), (.page 2 0 0 0 1, -210), (.page 2 0 0 1 0, -254), (.page 2 0 0 1 1, 51), (.page 2 0 1 0 0, 529), (.page 2 0 1 0 1, -471), (.page 2 1 0 0 0, -307), (.page 2 1 0 0 1, 511), (.page 2 1 1 0 1, 307), (.page 2 1 1 1 1, -511), (.triples 2 0 0, -210), (.triples 2 1 1, 86), (.ysym1 0 1 0 0 0 1, 182), (.ysym1 0 1 0 1 1 0, 182), (.ysym1 0 1 1 0 1 0, 238), (.ysym1 0 1 1 0 1 1, 238), (.ysym2 0 1 2 0 0 1, 96), (.ysym2 0 1 2 1 1 0, 73), (.ysym2 0 2 1 0 0 0, 86), (.ysym1 0 2 1 1 1 0, 1000), (.ysym1 0 2 1 1 1 1, 818), (.ysym2 0 2 1 1 1 1, 109), (.ysym2 1 0 0 1 0 1, 182), (.ysym1 1 0 1 0 0 0, 266), (.ysym2 1 0 1 0 0 1, 238), (.ysym1 1 0 1 0 1 0, 84), (.ysym2 1 0 1 0 1 1, 210), (.ysym1 1 0 1 1 1 1, 182), (.ysym2 1 1 0 0 0 0, 266), (.ysym2 1 1 0 1 0 0, 112), (.ysym2 1 1 0 1 1 1, 182), (.ysym1 1 1 1 0 1 0, 504), (.ysym2 1 1 1 0 1 1, 392), (.ysym2 1 1 1 1 0 0, 112), (.ysym1 1 1 1 1 0 1, 182), (.ysym2 1 1 2 0 0 0, 504), (.ysym1 1 1 2 1 1 0, 322), (.ysym2 1 1 2 1 1 1, 504), (.ysym1 1 2 1 0 0 0, 504), (.ysym1 1 2 1 1 1 0, 7), (.ysym1 1 2 1 1 1 1, 511), (.ysym1 2 0 0 0 1 0, 96), (.ysym2 2 0 0 0 1 1, 261), (.ysym2 2 0 0 1 0 0, 140), (.ysym2 2 0 1 0 0 0, 307), (.ysym1 2 0 1 0 0 1, 305), (.ysym1 2 0 1 0 1 1, 305), (.ysym2 2 0 1 1 1 1, 818), (.ysym2 2 1 0 0 0 1, 511), (.ysym1 2 1 0 1 0 1, 307), (.ysym1 2 1 0 1 1 1, 307), (.ysym1 2 1 1 0 0 1, 314), (.ysym2 2 1 1 0 1 0, 86), (.ysym1 2 1 1 0 1 1, 314), (.ysym2 2 1 1 1 0 1, 228)])

theorem no207 : NoHist [0, 0, 5, 31, 0, 1, 0] := noHist_of_cert [0, 0, 5, 31, 0, 1, 0] (c := cert207) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
