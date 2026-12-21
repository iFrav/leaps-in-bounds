# Checking R(B_4, B_7) ≤ 22

From the root of the proof checkout, with Lean 4.36.0, Lake and Python 3:

```sh
cd formal && sh attest/BookRamsey4722/verify.sh
```

`verify.sh` does the following and stops at the first failure:

1. `check_replay.py` checks the fixed request `replay.json`, the Lean version, and the hashes of
   `scripts/check_lean.lean` and `formal/LeapsInBounds/Statements/BookRamsey.lean` against upstream
   `1fb42a67317e3f71efb24619af88a7a69ca5e422`.
2. `lake build LeapsInBounds.Proofs.BookRamsey4722.Upper`.
3. `check_match.sh` compiles `Challenge.lean`, `Solution.lean` and `Match.lean` and checks that the three propositions
   are the same text. `Challenge.lean` is the statement with `sorry`; its warning is expected. `Match.lean` proves
   `UpperBound 4 7 22 ↔ ChallengeType` by `Iff.rfl`. `Solution.lean` proves the Challenge theorem by `upper`.
4. The unchanged platform checker `scripts/check_lean.lean` on `replay.json`. It replays every declaration of the
   imported `LeapsInBounds.Proofs` modules through the kernel and checks `LeapsInBounds.Proofs.BookRamsey4722.upper`
   against `UpperBound 4 7 22`, allowing only `propext`, `Classical.choice` and `Quot.sound`. Two negative controls
   ask for the same theorem at `UpperBound 4 7 21` and `LowerBound 4 7 22`.
5. `check_replay.py` on the checker's output: PASS only if the bound has no error and exactly the two controls fail
   with the expected type mismatch.

Set `REPLAY_OUT` to a new file to keep the checker's raw output; `replay-result.json` is that output from our run.
