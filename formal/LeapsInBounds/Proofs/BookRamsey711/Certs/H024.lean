module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 24: degrees 17:21,18:15,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert024 : Cert := (.leaf [(.rho 0, 592), (.rho 1, 592), (.rho 2, 170), (.wedge 0 0 0 0 0, 270), (.wedge 0 0 0 0 1, -267), (.wedge 0 0 1 0 1, 7), (.wedge 0 0 0 1 0, -53), (.wedge 0 0 1 1 0, -5), (.wedge 0 0 0 2 0, -329), (.wedge 0 0 1 2 0, 312), (.wedge 0 0 1 2 1, -370), (.wedge 0 2 0 0 0, -408), (.wedge 0 2 1 0 0, 275), (.wedge 0 2 1 1 1, 222), (.wedge 1 0 0 0 0, 317), (.wedge 1 0 1 0 0, -276), (.wedge 1 2 0 0 0, -238), (.wedge 1 2 0 0 1, 85), (.wedge 1 2 1 0 0, 105), (.wedge 1 2 1 0 1, -68), (.wedge 1 2 0 1 0, 190), (.wedge 1 2 0 1 1, -487), (.wedge 1 2 1 1 0, -190), (.wedge 1 2 1 1 1, 505), (.wedge 2 0 0 0 0, 572), (.wedge 2 0 1 0 1, -91), (.wedge 2 1 1 0 1, -111), (.page 0 0 0 0 0, -263), (.page 0 0 0 0 1, 53), (.page 0 0 0 1 0, 276), (.page 0 0 1 0 0, -312), (.page 0 0 1 0 1, 5), (.page 0 0 1 1 0, 276), (.page 0 2 1 1 0, -222), (.page 0 2 1 1 1, 370), (.page 1 2 0 0 0, -190), (.page 1 2 0 1 0, 374), (.page 1 2 0 1 1, -28), (.page 1 2 1 0 1, 190), (.page 1 2 1 1 0, 8), (.page 1 2 1 1 1, -394), (.page 2 0 0 0 0, 428), (.page 2 0 0 0 1, -572), (.page 2 0 0 1 0, -105), (.page 2 0 1 0 0, 238), (.page 2 0 1 1 0, -184), (.page 2 0 1 1 1, 91), (.page 2 1 0 0 1, 113), (.page 2 1 0 1 1, -57), (.page 2 1 1 0 1, 60), (.page 2 1 1 1 1, -110), (.triples 0 0 0, 7), (.ysym1 0 0 0 0 0 1, 317), (.ysym2 0 0 0 0 1 0, 319), (.ysym2 0 0 0 1 0 1, 274), (.ysym1 0 0 0 1 1 0, 276), (.ysym2 0 0 1 0 1 0, 276), (.ysym2 0 0 1 1 1 0, 276), (.ysym1 0 0 2 0 1 0, 276), (.ysym1 0 0 2 1 0 1, 317), (.ysym2 0 0 2 1 1 0, 222), (.ysym2 0 1 0 0 0 0, 317), (.ysym2 0 1 0 0 1 0, 317), (.ysym1 0 1 0 1 0 0, 276), (.ysym1 0 1 0 1 1 0, 276), (.ysym2 0 2 0 0 0 0, 592), (.ysym1 0 2 0 1 0 0, 275), (.ysym1 0 2 0 1 0 1, 275), (.ysym2 0 2 0 1 1 1, 370), (.ysym1 0 2 1 1 1 1, 592), (.ysym1 1 0 0 0 0 0, 317), (.ysym1 1 0 0 0 0 1, 317), (.ysym1 1 2 0 0 1 0, 459), (.ysym1 1 2 0 0 1 1, 57), (.ysym1 1 2 0 1 0 0, 105), (.ysym1 1 2 0 1 0 1, 295), (.ysym1 1 2 1 0 0 1, 190), (.ysym1 1 2 1 1 1 0, 512), (.ysym1 1 2 1 1 1 1, 110), (.ysym1 2 0 0 0 0 0, 1000), (.ysym1 2 0 0 0 1 0, 408), (.ysym2 2 0 0 1 0 0, 513), (.ysym2 2 0 1 0 0 0, 428), (.ysym2 2 0 1 1 0 0, 238), (.ysym2 2 0 1 1 1 1, 683), (.ysym1 2 1 0 0 0 0, 428), (.ysym2 2 1 0 0 0 1, 572), (.ysym1 2 1 0 0 1 0, 238), (.ysym2 2 1 0 1 0 0, 105), (.ysym1 2 1 0 1 0 1, 60), (.ysym2 2 1 0 1 1 0, 184), (.ysym1 2 1 0 1 1 1, 462), (.ysym1 2 1 1 0 0 1, 113), (.ysym2 2 1 1 0 1 0, 190), (.ysym1 2 1 1 0 1 1, 516), (.ysym1 2 1 1 1 0 0, 190), (.ysym2 2 1 1 1 0 1, 572)])

theorem no024 : NoHist [0, 0, 0, 21, 15, 1, 0] := noHist_of_cert [0, 0, 0, 21, 15, 1, 0] (c := cert024) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
