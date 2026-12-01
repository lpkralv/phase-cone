# Lean formalizations for phase cones and Goldbach series

This Lean 4 project accompanies three papers by Louis P. Slothouber on non-cancellation of Gamma-weighted sums and natural boundaries of additive Dirichlet series. The proofs use Lean 4.35.0 and Mathlib at `56a0058`. The classical estimates and zero hypotheses appear as explicit arguments to the theorems that use them.

## Contents

- [Phase cones for Gamma-weighted atoms of additive Dirichlet series](phase-cone/README.md)
- [The natural boundary of the filtered prime-pair Dirichlet series](t0-boundary/README.md)
- [Natural boundaries and real-point limits for class-one Goldbach series](class-one/README.md)

Each paper's README maps its numbered results to the Lean files and summarizes the premises and scope. The source manifest lists the local import closure for each paper. [Source manifest](MANIFEST.md)

For the cone and T₀ submissions, the Challenge files give the complete signatures. The cone paper’s Appendix A prints the polynomial sector theorem and shared definitions and describes the other numbered declarations. The T₀ appendix prints Theorem 5.1. [Cone Challenge](Palomar/PhaseCone/Challenge.lean) · [T₀ Challenge](Palomar/T0Boundary/Challenge.lean)

The declaration lists omit shared Lean and Mathlib vocabulary such as `Complex.Gamma`, `MeromorphicOn` and `Tendsto`.

## Release

The cone and T₀ papers cite repository release `v1.0` with Lean 4.34.0. Class-one v3 cites release `v1.2`. The Palomar submission branch uses Lean 4.35.0. One build from a clean clone checks the Lean results of all three papers. [Repository](https://github.com/lpkralv/phase-cone)

- Phase cones for Gamma-weighted atoms of additive Dirichlet series. The corrected text is Hexagon v1 and Zenodo v2. The T₀ and class-one papers cite the pre-correction Zenodo v1. [Hexagon 2611.01111v1](https://hexagonmath.org/2611.01111v1) · [Zenodo v2](https://doi.org/10.5281/zenodo.24551931) · [Zenodo v1](https://doi.org/10.5281/zenodo.24550714)
- The natural boundary of the filtered prime-pair Dirichlet series, Hexagon and Zenodo v1. [Hexagon 2611.01112v1](https://hexagonmath.org/2611.01112v1) · [Zenodo v1](https://doi.org/10.5281/zenodo.24551160)
- Natural boundaries and real-point limits for class-one Goldbach series. This submission compares statements for v3. The cone paper's bibliography cites v1. [Hexagon 2611.01114v3](https://hexagonmath.org/2611.01114v3) · [Zenodo v3](https://doi.org/10.5281/zenodo.24613364) · [Hexagon 2611.01114v1](https://hexagonmath.org/2611.01114v1) · [Zenodo v1](https://doi.org/10.5281/zenodo.24551268)

## Changes in v1.2

The primitive L-function local expansion is proved from GRH at the modulus or from finitely many off-line zeros. New class-one boundary theorems allow finitely many off-line zeros in place of GRH, and a separate result derives the boundary at `q = 2` by Euler deletion from the unrestricted series. The remaining classical estimates are explicit premises.

## Changes in v1.1

The class-one development now proves the unsubtracted real-point limit and its sign for every integer `r ≥ 2`, assuming RH, Z2 and Z3. Lean certifies the four low zeros and the integer gap containing the sign-change threshold.

## Build and check

Elan reads `lean-toolchain` to select Lean, and Lake uses `lake-manifest.json` for the dependency revisions. Install elan and run the commands below from the repository root. [Elan installation](https://github.com/leanprover/elan)

The dependency is the [zeta project](https://github.com/smmercuri/zeta) by Salvatore Mercuri and Bhavik Mehta, licensed under Apache-2.0, pinned at `4704234df2d97563936adcaf0b89e2f8955389f9`. Our low-zero modules are built on it. Zeta brings Mathlib, the smmercuri fork of PrimeNumberTheoremAnd at `16a8986`, and LeanCert. Cite: Mercuri and Mehta, "Certifying the Riemann hypothesis up to bounded height in Lean", 2026, https://github.com/smmercuri/zeta.

```sh
lake exe cache get
lake build
./scripts/check_axioms.sh
```

The first build compiles the PrimeNumberTheoremAnd fork and zeta's libraries. On 2026-11-27, a clean-clone run of these commands completed with 9959 build jobs and 85 axiom reports, using only `propext`, `Classical.choice` and `Quot.sound`.

Use `import GoldbachBoundaries` to load the complete development. The check files print the axiom dependencies of the public theorems in the corresponding README maps. They omit definitions and private helpers. The check script runs all three files and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. To inspect one paper's output directly, pass its check file to `lake env lean`.

```sh
lake env lean phase-cone/Check.lean
lake env lean t0-boundary/Check.lean
lake env lean class-one/Check.lean
```

The local `GoldbachBoundaries` development has five `sorry` placeholders in `Paper2/Statements.lean`, all outside the cited results. The pinned `PrimeNumberTheoremAnd` dependency also emits two `sorry` warnings from `Wiener.lean` during the build. The axiom checks confirm that none of the checked declarations depends on any of these placeholders. [Local source declarations](GoldbachBoundaries/Paper2/Statements.lean)

## Use of AI

Louis P. Slothouber posed the research questions, chose the research direction and designed the verification process. Anthropic Claude and OpenAI GPT models did much of the mathematical work, reviewed the arguments and wrote the Lean development. A GPT model drafted the cone and T₀ manuscripts, and a Claude model revised them. Slothouber relies on the Lean kernel and the axiom checks for the formal proofs. No human mathematician has checked the proofs line by line. Slothouber takes responsibility for the work.

## Corrections and licenses

Please report corrections through the Issues tab of this GitHub repository. Include the paper result or Lean declaration when possible.

Copyright 2026 Louis P. Slothouber. The Lean code, scripts and build files use the Apache License 2.0. [LICENSE](LICENSE)

The papers and repository documentation use Creative Commons Attribution 4.0 International. [LICENSE-docs](LICENSE-docs)

## Palomar

The branch `palomar-v4.35` carries three submission packages for the same repository
snapshot. Each has its own statement-only Challenge, proved Solution, metadata
and Comparator configuration.

| Paper package | Metadata | Comparator |
| --- | --- | --- |
| Phase cone | [formalization.yaml](phase-cone/formalization.yaml) | [comparator.json](phase-cone/comparator.json) |
| T₀ boundary | [formalization.yaml](t0-boundary/formalization.yaml) | [comparator.json](t0-boundary/comparator.json) |
| Class-one Goldbach series | [formalization.yaml](class-one/formalization.yaml) | [comparator.json](class-one/comparator.json) |

The metadata gives versioned paper records, the assumptions and the source
correspondence for the statements selected for comparison. Supply the metadata
and Comparator paths in the table explicitly for the pinned submission commit.
The mechanical preflight passes these paths and the same commit SHA to each package run. [Palomar workflow](.github/workflows/palomar.yml)
