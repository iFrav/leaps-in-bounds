module

public import LeapsInBounds.Proofs.BookRamsey711.Refined

/-! Refined size vectors for the histogram 17:36,18:1 and their certificates. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711

def refBc0 : Cert := (.leaf [(.rho 1, -1000), (.wedge 0 0 1 2 0, 403), (.wedge 0 0 1 2 1, -252), (.wedge 0 1 0 1 0, -281), (.wedge 0 1 0 1 1, 21), (.wedge 0 1 1 1 0, 452), (.wedge 0 1 1 1 1, -246), (.wedge 0 1 0 2 0, 597), (.wedge 0 2 1 1 1, 151), (.wedge 1 0 1 1 0, -203), (.wedge 1 1 0 0 0, 301), (.wedge 1 1 1 1 0, 229), (.wedge 1 1 1 1 1, -266), (.wedge 1 1 1 2 0, -566), (.wedge 1 1 1 2 1, 469), (.wedge 1 2 0 0 0, -331), (.page 0 2 1 1 0, -151), (.page 0 2 1 1 1, 252), (.page 1 1 0 0 1, -265), (.page 1 1 0 1 0, -265), (.page 1 1 0 1 1, 470), (.page 1 1 1 0 0, 302), (.page 1 1 1 1 0, -432), (.page 1 1 1 1 1, 267), (.page 1 2 0 0 0, -265), (.page 1 2 0 0 1, 331), (.triples 0 1 1, 21), (.triples 1 1 2, -265), (.ysym1 0 0 2 1 0 1, 403), (.ysym2 0 0 2 1 1 0, 151), (.ysym1 0 1 1 1 0 0, 432), (.ysym1 0 1 1 1 0 1, 432), (.ysym1 0 1 2 0 0 0, 597), (.ysym2 0 2 0 1 1 1, 252), (.ysym1 1 0 1 0 0 0, 302), (.ysym1 1 0 1 0 1 0, 302), (.ysym2 1 0 1 1 0 0, 228), (.ysym1 1 0 1 1 0 1, 267), (.ysym2 1 0 1 1 1 0, 432), (.ysym1 1 0 1 1 1 1, 267), (.ysym2 1 0 2 0 0 0, 597), (.ysym2 1 1 0 0 0 0, 302), (.ysym1 1 1 0 0 0 1, 37), (.ysym2 1 1 0 0 1 1, 470), (.ysym2 1 1 0 1 0 0, 302), (.ysym2 1 1 0 1 1 1, 267), (.ysym1 1 1 1 0 1 0, 265), (.ysym2 1 1 1 0 1 1, 470), (.ysym2 1 1 1 1 0 0, 530), (.ysym1 1 1 1 1 0 1, 698), (.ysym2 1 1 2 0 0 0, 265), (.ysym1 1 1 2 1 1 0, 302)])

theorem refBok0 : certOk (refProf [(17, 0, 18), (17, 2, 18), (18, 0, 1)]) [] refBc0 = true := by decide +kernel

def refBTable : List (List (ℕ × ℕ × ℕ) × Cert) := [([(17, 0, 18), (17, 2, 18), (18, 0, 1)], refBc0)]

theorem refBTable_ok : ∀ x ∈ refBTable, certOk (refProf x.1) [] x.2 = true := by
  intro x hx
  simp only [refBTable, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exacts [refBok0]

end LeapsInBounds.Proofs.BookRamsey711
