module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 156: degrees 16:2,17:33,18:1,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert156 : Cert := (.leaf [(.rho 3, 9538), (.wedge 0 1 0 1 0, -14), (.wedge 0 1 0 1 1, -5), (.wedge 0 1 1 1 1, 9), (.wedge 0 1 0 2 0, -283), (.wedge 0 1 0 2 1, 206), (.wedge 0 3 1 1 0, 516), (.wedge 1 0 0 1 0, 14), (.wedge 1 0 0 1 1, 14), (.wedge 1 0 1 1 0, -9), (.wedge 1 0 1 1 1, -9), (.wedge 1 0 0 2 0, 66), (.wedge 1 1 0 1 0, -4), (.wedge 1 1 0 1 1, -4), (.wedge 1 1 1 1 0, -4), (.wedge 1 1 1 1 1, -4), (.wedge 1 2 0 1 0, -217), (.wedge 1 2 1 1 0, 206), (.wedge 1 2 0 3 0, 272), (.wedge 1 3 0 0 1, 516), (.wedge 1 3 1 0 0, 10000), (.wedge 1 3 1 1 0, -82), (.wedge 1 3 1 1 1, -82), (.wedge 1 3 0 2 0, 5870), (.wedge 1 3 0 2 1, -283), (.wedge 1 3 1 2 1, 3179), (.wedge 3 0 1 1 0, -516), (.wedge 3 0 1 1 1, -7011), (.wedge 3 0 1 2 1, 3505), (.wedge 3 1 0 1 0, 295), (.wedge 3 1 0 1 1, 295), (.wedge 3 1 1 1 0, 378), (.wedge 3 1 1 1 1, 378), (.wedge 3 1 0 2 1, 489), (.wedge 3 2 0 1 0, -6359), (.page 1 2 0 0 0, 217), (.page 1 2 0 0 1, -272), (.page 1 2 1 0 0, 283), (.page 1 2 1 0 1, -206), (.page 3 0 1 1 0, -3505), (.page 3 0 1 1 1, 7011), (.page 3 2 0 0 1, 6359), (.page 3 2 0 1 1, -3179), (.triples 1 1 1, -4), (.triples 3 1 1, 295), (.ysym2 0 1 1 0 1 0, 9), (.ysym2 0 1 1 0 1 1, 9), (.ysym1 0 1 1 1 0 0, 9), (.ysym1 0 1 1 1 0 1, 9), (.ysym1 0 1 1 1 1 0, 9), (.ysym1 0 1 1 1 1 1, 9), (.ysym1 0 1 2 0 1 0, 206), (.ysym1 0 1 2 0 1 1, 206), (.ysym1 0 3 1 1 0 0, 516), (.ysym1 0 3 1 1 0 1, 516), (.ysym1 1 0 1 0 0 0, 14), (.ysym1 1 0 1 0 0 1, 14), (.ysym1 1 0 1 0 1 0, 14), (.ysym1 1 0 1 0 1 1, 14), (.ysym1 1 0 2 0 0 0, 283), (.ysym2 1 0 2 0 0 1, 272), (.ysym1 1 0 2 0 1 0, 283), (.ysym2 1 0 2 0 1 1, 206), (.ysym2 1 2 0 0 0 0, 217), (.ysym2 1 2 0 1 0 0, 283), (.ysym1 1 2 1 1 0 0, 489), (.ysym1 1 2 3 0 0 0, 489), (.ysym2 1 2 3 1 0 0, 283), (.ysym1 1 3 0 0 1 1, 516), (.ysym1 1 3 0 1 0 1, 10000), (.ysym1 1 3 2 0 0 0, 5870), (.ysym2 1 3 2 0 1 1, 206), (.ysym1 1 3 2 1 1 0, 3179), (.ysym1 2 1 1 0 1 0, 489), (.ysym2 2 1 1 1 0 0, 489), (.ysym2 2 1 3 0 0 0, 489), (.ysym1 2 3 1 0 0 0, 489), (.ysym2 3 1 0 0 1 1, 516), (.ysym2 3 1 0 1 1 0, 10000), (.ysym1 3 1 1 1 0 0, 82), (.ysym1 3 1 1 1 0 1, 82), (.ysym1 3 1 1 1 1 0, 82), (.ysym1 3 1 1 1 1 1, 82), (.ysym2 3 1 2 0 0 0, 5870), (.ysym1 3 1 2 0 1 1, 489), (.ysym2 3 1 2 1 0 1, 3179)])

theorem no156 : NoHist [0, 0, 2, 33, 1, 1, 0] := noHist_of_cert [0, 0, 2, 33, 1, 1, 0] (c := cert156) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
