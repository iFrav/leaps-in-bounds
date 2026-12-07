module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 227: degrees 15:1,17:29,18:7. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert227 : Cert := (.leaf [(.rho 0, 1000), (.wedge 0 1 0 1 0, 18), (.wedge 0 1 1 1 1, -4), (.wedge 0 1 0 2 0, -66), (.wedge 0 1 0 2 1, 58), (.wedge 1 0 0 1 0, 56), (.wedge 1 0 1 1 0, -79), (.wedge 1 0 0 2 0, -539), (.wedge 1 0 0 2 1, 387), (.wedge 1 0 1 2 0, 458), (.wedge 1 0 1 2 1, -445), (.wedge 1 1 1 0 0, -3), (.wedge 1 1 0 1 0, 1), (.wedge 1 1 0 1 1, 1), (.wedge 1 1 1 1 0, 16), (.wedge 1 1 1 1 1, -17), (.wedge 1 2 0 1 0, -18), (.wedge 1 2 0 1 1, -3), (.wedge 1 2 1 1 0, 18), (.wedge 2 0 0 1 0, 210), (.wedge 2 0 1 1 0, -87), (.wedge 2 0 0 2 0, -331), (.wedge 2 0 0 2 1, 321), (.wedge 2 0 1 2 0, 454), (.wedge 2 0 1 2 1, -321), (.wedge 2 1 0 1 0, 18), (.wedge 2 1 1 1 1, -18), (.wedge 2 2 0 0 0, -138), (.wedge 2 2 0 0 1, 138), (.page 0 1 0 0 0, -74), (.page 0 1 0 1 0, 481), (.page 0 1 0 1 1, -445), (.page 0 1 1 0 0, -458), (.page 0 1 1 0 1, 445), (.page 0 1 1 1 0, 83), (.page 0 1 1 1 1, -14), (.page 0 2 0 0 0, 468), (.page 0 2 0 0 1, -321), (.page 0 2 0 1 0, -210), (.page 0 2 1 0 0, 87), (.page 0 2 1 1 0, -454), (.page 0 2 1 1 1, 459), (.page 1 1 1 0 0, -15), (.page 1 1 1 0 1, 3), (.page 1 1 1 1 1, 18), (.triples 1 1 1, 1), (.ysym1 0 1 1 0 0 1, 18), (.ysym2 0 1 1 0 1 0, 537), (.ysym1 0 1 1 1 0 0, 79), (.ysym2 0 1 1 1 0 1, 445), (.ysym1 0 1 1 1 1 0, 79), (.ysym1 0 1 2 0 0 0, 539), (.ysym2 0 1 2 0 0 1, 321), (.ysym1 0 1 2 0 1 0, 539), (.ysym1 0 1 2 1 0 1, 445), (.ysym2 0 1 2 1 1 0, 541), (.ysym1 0 1 2 1 1 1, 445), (.ysym2 0 2 1 0 0 0, 679), (.ysym1 0 2 1 1 0 0, 87), (.ysym1 0 2 1 1 1 0, 87), (.ysym2 0 2 1 1 1 1, 459), (.ysym1 0 2 2 0 0 0, 468), (.ysym1 0 2 2 0 1 0, 331), (.ysym2 0 2 2 0 1 1, 321), (.ysym2 0 2 2 1 0 0, 541), (.ysym1 0 2 2 1 0 1, 321), (.ysym1 0 2 2 1 1 1, 321), (.ysym1 1 0 1 0 0 0, 56), (.ysym1 1 0 1 0 0 1, 56), (.ysym2 1 0 1 0 1 0, 18), (.ysym1 1 0 1 1 1 1, 18), (.ysym1 1 0 2 0 1 0, 387), (.ysym1 1 0 2 0 1 1, 387), (.ysym1 1 0 2 1 0 0, 458), (.ysym1 1 0 2 1 0 1, 458), (.ysym2 1 1 0 1 1 1, 18), (.ysym1 1 1 1 1 0 1, 18), (.ysym2 1 1 2 1 0 1, 3), (.ysym2 1 1 2 1 1 1, 18), (.ysym2 1 2 1 0 1 0, 15), (.ysym1 1 2 1 1 0 0, 18), (.ysym1 1 2 1 1 0 1, 18), (.ysym1 1 2 1 1 1 1, 18), (.ysym1 2 0 1 0 0 0, 210), (.ysym1 2 0 1 0 0 1, 210), (.ysym2 2 0 2 0 0 0, 138), (.ysym1 2 0 2 0 1 0, 321), (.ysym1 2 0 2 0 1 1, 321), (.ysym1 2 0 2 1 0 0, 454), (.ysym1 2 0 2 1 0 1, 454), (.ysym1 2 1 1 0 0 0, 18), (.ysym1 2 1 1 0 0 1, 18), (.ysym1 2 1 1 0 1 0, 18), (.ysym2 2 1 1 1 0 0, 18), (.ysym1 2 2 0 0 1 0, 138)])

theorem no227 : NoHist [0, 1, 0, 29, 7, 0, 0] := noHist_of_cert [0, 1, 0, 29, 7, 0, 0] (c := cert227) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
