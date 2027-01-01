# Verification Code: Absolute Separability with Three Spectral Deficits and Bounds for Four

Code companion containing the Lean 4.36.0 formalization and exact integer/rational verification scripts.

## Layout

- `lean/` — 12-module Lean 4.36.0 formalization (`RankThreeEndpoint.lean`, `RankThreeEndpoint/*.lean`) and `final_lean_manifest.json`
- `verify/` — 8-script standalone exact integer/rational verification suite (`verify_all_paper2.py`, `paper2_verify_manifest.json`, `r2/`, `r3/`, `r4/`, `r5/`)

## Run Python Certificates

Tested with Python 3.14.7, NumPy 2.5.2, and SymPy 1.14.0 (default mode is read-only):

```bash
cd verify
python -B verify_all_paper2.py
```

Pass `--write-manifest` only to regenerate `paper2_verify_manifest.json`. Preserve file line endings so embedded SHA-256 pins hold.

## Build Lean 4.36.0 Formalization

Copy `lean/RankThreeEndpoint.lean` and `lean/RankThreeEndpoint/` into a Lake project pinned to:

- Lean `4.36.0` (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

Then run `lake update`, `lake exe cache get`, and `lake build RankThreeEndpoint`.
