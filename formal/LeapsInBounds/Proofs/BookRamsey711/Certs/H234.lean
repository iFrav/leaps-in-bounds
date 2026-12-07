module

public import LeapsInBounds.Proofs.BookRamsey711.Fit

/-! Histogram 234: degrees 15:1,17:34,18:1,19:1. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def cert234 : Cert := (.leaf [(.wedge 0 1 0 1 0, -789), (.wedge 0 1 1 1 0, 211), (.wedge 0 1 1 1 1, 1000), (.wedge 1 0 0 1 0, 789), (.wedge 1 0 0 1 1, 789), (.wedge 1 0 1 1 0, -1000), (.wedge 1 0 1 1 1, -1000), (.wedge 1 1 0 1 0, 5), (.wedge 1 1 0 1 1, 5), (.wedge 1 1 1 1 0, 5), (.wedge 1 1 1 1 1, 5), (.wedge 1 3 0 1 0, -947), (.wedge 1 3 0 1 1, -947), (.wedge 1 3 1 1 0, 842), (.wedge 1 3 1 1 1, 842), (.wedge 3 1 0 1 0, 947), (.wedge 3 1 0 1 1, 105), (.wedge 3 1 1 1 1, -842), (.triples 1 1 1, 5), (.ysym2 0 1 1 0 1 0, 789), (.ysym2 0 1 1 0 1 1, 789), (.ysym1 0 1 1 1 0 0, 1000), (.ysym1 0 1 1 1 0 1, 1000), (.ysym1 0 1 1 1 1 0, 1000), (.ysym1 0 1 1 1 1 1, 1000), (.ysym1 1 0 1 0 0 0, 789), (.ysym1 1 0 1 0 0 1, 789), (.ysym1 1 0 1 0 1 0, 789), (.ysym1 1 0 1 0 1 1, 789), (.ysym1 1 3 1 1 0 0, 842), (.ysym1 1 3 1 1 0 1, 842), (.ysym1 1 3 1 1 1 0, 842), (.ysym1 1 3 1 1 1 1, 842), (.ysym1 3 1 1 0 0 0, 947), (.ysym1 3 1 1 0 0 1, 947), (.ysym1 3 1 1 0 1 0, 947), (.ysym1 3 1 1 0 1 1, 947), (.ysym2 3 1 1 1 0 0, 842), (.ysym2 3 1 1 1 0 1, 842)])

theorem no234 : NoHist [0, 1, 0, 34, 1, 1, 0] := noHist_of_cert [0, 1, 0, 34, 1, 1, 0] (c := cert234) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711
