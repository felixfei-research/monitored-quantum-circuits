# Monitored-circuit verification

This project formalizes the three Haar principal theorems of [the preprint](https://doi.org/10.5281/zenodo.24681519): the half-chain spectral volume law, one fixed encoder with uniform prefix recovery bounds, and exponentially delayed purification. The model includes the original independent measurement locations and actual Born outcome probabilities.

## Run

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3. From this directory in a fresh checkout:

```sh
lake exe cache get
python3 verify.py
```

[lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) pins Mathlib to [f897ebcf72cd16f89ab4577d0c826cd14afaafc7](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and fixes its dependencies.

The driver builds the exported project, compiles the circuit aggregate, audits axioms, and checks [CoreStatements.lean](CoreStatements.lean). It regenerates the aggregate and audit drivers and writes `logs/` and `verification_report.json`. Run it in a fresh checkout; the historical records in `certificate_round5/` remain available separately.

## Statements and recorded evidence

[core_endpoints.json](core_endpoints.json) maps the manuscript claims to seven declarations, including the Rényi and von Neumann consequences and prefix dependence of the decoder. The main sources are:

- [QuantumPRLSpectrum.lean](Research/QuantumPRLSpectrum.lean)
- [QuantumTemporalSelection.lean](Research/QuantumTemporalSelection.lean)
- [QuantumPRLPurification.lean](Research/QuantumPRLPurification.lean)

The archived [build](certificate_round5/lake_build.log), [core statements](certificate_round5/core_statements.log), and [extracted circuit axiom audit](certificate_round5/circuit_axioms_extracted.log) record the original verification. The extracted audit belongs to that historical run; it is not a new execution of the publication export. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The formal endpoints cover the stated Haar parameter window. The exact-design and Clifford extensions, other cuts, and early-time consequences are separate analytical results. [Finite checks](../finite_checks/README.md) verify selected identities and geometries.
