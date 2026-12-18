# Exact four-phase noise threshold

For four unit phases, the normalized squared intensity with uniform noise is in the uniform closure of the convex hull of bounded, continuous two-character responses exactly when the noise parameter is at least \(1/7\).

The project encodes the quotient by common phase using the phase-zero gauge. Its single compared declaration is `EndpointTheorem.exact_threshold`. The theorem is bi-conditional, for noise in \([0,1]\), and the positive direction uses a finite convex mixture. The higher-dimensional manuscript results are not claimed by this audit.

## Reproduction

On a compatible Linux runner with the protected sandbox intact:

```sh
lake exe cache get
lake build
lake comparator --config comparator.json --paranoid
```

`Challenge.lean` deliberately gives the statement without a proof. The matching proof is imported by `Solution.lean`. A successful local Lean build is not a Comparator or registry receipt.

The mathematical preprint is submitted separately to Hexagon. The
`reproduction/` directory contains separate exact-arithmetic checks, independent
of the formal statement's kernel replay. Run all three with assertions enabled:

```sh
python3 reproduction/check_lower.py
python3 reproduction/check_square.py
python3 reproduction/check_radial_chart.py
```

The first check evaluates the witness on every two-character matrix over the
ternary subgroup. The other scripts check the 53-square and alternate 27-piece
range certificates. The box counts and higher-dimensional inequalities are
not part of the compared Lean statement.

## Verification status

Both directions passed independent pinned Lean 4.35.0 and Mathlib checks, with only the three standard axioms. The modular export received direct Lean and NanoDa kernel checks. The protected local Comparator did not start because of host sandbox restrictions. Palomar runs its own protected verification; no registry acceptance is claimed. The code is Apache-2.0. AI systems contributed substantially to the proof, formalization, checking and manuscript.
