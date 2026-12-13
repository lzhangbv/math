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
