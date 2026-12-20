# Contributing

Thank you for your interest in `anderson4d`.

This repository is a research formalization. Issues reporting reproducible
build failures, broken documentation links, statement-fidelity questions, or
small improvements are welcome. For a substantial mathematical or
architectural change, please open an issue before preparing a pull request so
that its scope and paper correspondence can be agreed first.

## Development setup

Lean and Mathlib are pinned to v4.37.0. Mathlib is the only direct Lake
dependency. The default build covers `Anderson4D`, `Challenge` and `Solution`.

```sh
lake exe cache get
lake build
```

Run the complete project gate before submitting a pull request.

```sh
bash scripts/release_gate.sh
```

## Contribution requirements

- Keep `Anderson4D.main_law` unconditional for finite Fourier-mode families.
  The library proves the five moment conditions used from Proposition 3.6.
- Keep `Challenge.lean` independent of the library. It imports only Mathlib
  and contains the sole Palomar placeholder for `Anderson4D.theorem11`.
  Prove the same statement in `Solution.lean` without importing Challenge.
- Do not add proof holes, project-specific axioms or `native_decide`.
- Preserve the normalizations and public interfaces documented in
  `docs/DESIGN.md`.
- For a result corresponding to the paper, identify its paper number and
  update `docs/PAPER_TO_LEAN.md`, `BLUEPRINT.md` and the TeX sources in
  `blueprint/src/` when applicable.
- Start each Lean source with `module`. Add a `public import` for each
  new library module to `Anderson4D.lean`.
- Keep generated files such as `.lake/` and `blueprint/web/` out of commits.

Pull requests should explain the mathematical change, list the declarations
affected, and include the verification commands that passed.

Unless explicitly stated otherwise, submitted contributions are licensed
under the repository's Apache License 2.0.
