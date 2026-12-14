#!/bin/sh
# Run from the project directory or pass the path to this script.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

# A distributed source archive has a manifest. Check it before running the build.
if [ -f SHA256SUMS ]; then
  python3 - <<'PY'
from hashlib import sha256
from pathlib import Path

entries = Path("SHA256SUMS").read_text(encoding="utf-8").splitlines()
for line in entries:
    digest, name = line.split("  ", 1)
    path = Path(name)
    if path.is_absolute() or ".." in path.parts or path.is_symlink():
        raise SystemExit(f"Invalid file name in manifest: {name}")
    if not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Missing or changed file: {name}")
print(f"Verified {len(entries)} archive members.")
PY
fi

# The KTV library needs only mathlib. Keep the default two-torus check unchanged.
if [ "${1:-}" = ktv ]; then
  lake build DirectedKTV VerifyDirectedKTV
  lake env lean AuditDirectedKTV.lean
  LEAN_NUM_THREADS=2 lake env leanchecker -v --fresh VerifyDirectedKTV
  LEAN_NUM_THREADS=1 lake env lean --run tools/KernelValidation.lean VerifyDirectedKTV \
    Q8.Rev.theorem11 Q8.Rev.corollary12_bipartite Q8.Rev.corollary12_simple \
    Q8.Matching.comparison Q8.Rev.theorem21_simple \
    VerificationKTV.checked_directed VerificationKTV.checked_bipartite \
    VerificationKTV.checked_simple VerificationKTV.checked_matching
  printf '%s\n' 'Directed KTV build, axiom audit and both kernel replays passed.'
  exit 0
fi

python3 tools/fetch_oai.py
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Fourier/AddCircleMulti.olean ]; then
  lake exe cache get
fi
lake build Bourgain VerifyBourgain VojtaBridge
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Bourgain VerifyBourgain VojtaBridge
LEAN_NUM_THREADS=1 lake env lean --run tools/KernelValidation.lean VerifyBourgain \
  Bourgain.theoremA Bourgain.theoremB Bourgain.bourgain Bourgain.bourgain_eigenfunctions \
  Bourgain.bourgain_integral Bourgain.bourgain_norm Independent.checked_square \
  Independent.checked_eigen Independent.spectrum_iff Independent.moment_integrable \
  VerificationB.checked_cover Bourgain.Gauss.support_iff Bourgain.Gauss.height_coord
printf '%s\n' 'Build, axiom audit and both kernel replays passed.'
