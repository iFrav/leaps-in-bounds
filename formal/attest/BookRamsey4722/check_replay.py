"""Checks for verify.sh.

  python3 check_replay.py            the request, the pinned upstream files and the toolchain
  python3 check_replay.py OUT.json   the checker's output: exactly the two negative controls fail, on type
"""
import hashlib, json, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
MODULE = "LeapsInBounds.Proofs.BookRamsey4722.Upper"
THM = "LeapsInBounds.Proofs.BookRamsey4722.upper"
TARGET = "book-ramsey-4-7-upper-22"
CONTROLS = {"control-upper-21": "UpperBound 4 7 21", "control-lower-22": "LowerBound 4 7 22"}
PINS = {  # daniel-munro/leaps-in-bounds 1fb42a67317e3f71efb24619af88a7a69ca5e422
    "../scripts/check_lean.lean": "671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd",
    "LeapsInBounds/Statements/BookRamsey.lean": "87cf3ad22d72aa0a2a4a6662fce2a87c7df1beddf9c5410cf60147b286d3890f",
}


def fail(msg):
    sys.exit("FAIL: " + msg)


def no_dups(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            fail("duplicate key " + k)
        d[k] = v
    return d


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=no_dups)


def check_request():
    def entry(i, bound, n):
        return {"id": i, "statementModule": "LeapsInBounds.Statements.BookRamsey",
                "statement": "LeapsInBounds.BookRamsey." + bound, "args": [4, 7, n],
                "proofModule": MODULE, "theorem": THM}
    want = [entry(TARGET, "UpperBound", 22), entry("control-upper-21", "UpperBound", 21),
            entry("control-lower-22", "LowerBound", 22)]
    if load(HERE / "replay.json") != want:
        fail("replay.json is not the fixed request")


def preflight():
    check_request()
    for path, digest in PINS.items():
        if hashlib.sha256((FORMAL / path).read_bytes()).hexdigest() != digest:
            fail("not the pinned upstream file: " + path)
    ver = subprocess.run(["lean", "--version"], cwd=FORMAL, capture_output=True, text=True).stdout
    if not re.search(r"version 4\.36\.0\b", ver):
        fail("Lean 4.36.0 required, found: " + ver.strip())
    print("preflight OK")


def check_output(path):
    check_request()
    errs = load(path)
    if not isinstance(errs, dict) or set(errs) != set(CONTROLS):
        fail("expected errors for exactly the two controls, got " + json.dumps(errs))
    for key, want in CONTROLS.items():
        msg = errs[key]
        m = re.fullmatch(re.escape(THM) + r" has type `(.*)`, not `(.*)`", msg, re.S)
        if not m:
            fail(key + ": not a type mismatch: " + msg)
        exp = re.sub(r"\(OfNat\.ofNat(?:\.\{0\})? Nat (\d+) \(instOfNatNat \1\)\)", r"\1", m.group(2))
        if " ".join(exp.split()) != "LeapsInBounds.BookRamsey." + want:
            fail(key + ": unexpected expected type " + m.group(2))
    print("PASS")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        preflight()
    elif len(sys.argv) == 2:
        check_output(sys.argv[1])
    else:
        sys.exit(__doc__)
