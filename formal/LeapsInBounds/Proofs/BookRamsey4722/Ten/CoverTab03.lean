module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabP03_0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T03

set_option maxRecDepth 100000

theorem ok : TabSpec RL s T := by
  intro k hk
  rw [nP] at hk
  match k, hk with
  | 0, _ => exact c0
  | 1, _ => exact c1
  | 2, _ => exact c2
  | n + 3, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T03
