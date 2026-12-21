module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabP06_0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T06

set_option maxRecDepth 100000

theorem ok : TabSpec RL s T := by
  intro k hk
  rw [nP] at hk
  match k, hk with
  | 0, _ => exact c0
  | 1, _ => exact c1
  | 2, _ => exact c2
  | 3, _ => exact c3
  | 4, _ => exact c4
  | 5, _ => exact c5
  | 6, _ => exact c6
  | n + 7, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T06
