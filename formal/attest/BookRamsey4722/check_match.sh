#!/bin/sh
# Compile the three statement files and check that their propositions are the same text. Any failure is fatal.
set -eu
cd "$(dirname "$0")/../.."
d=attest/BookRamsey4722
for f in Challenge Solution Match; do
  echo "== $f"
  lake env lean "$d/$f.lean"
done
python3 - "$d" <<'PY'
import re, sys
from pathlib import Path
d = Path(sys.argv[1])
def prop(name, pat):
    found = re.findall(pat, (d / (name + ".lean")).read_text(encoding="utf-8"), re.M | re.S)
    if len(found) != 1:
        sys.exit("FAIL: no unique statement in " + name)
    return " ".join(found[0].split())
thm = r"^theorem book_ramsey_4_7_upper_22\s*:\s*(.*?)\s*:="
a = prop("Challenge", thm); b = prop("Solution", thm)
c = prop("Match", r"^abbrev ChallengeType\s*:\s*Prop\s*:=\s*(.*?)\n\s*\n")
if not (a == b == c):
    sys.exit("FAIL: the statement texts differ")
print("statement texts identical")
PY
