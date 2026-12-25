# anderson4d

**[Live project site](https://sairmath.github.io/anderson4d_lean/)** ·
**[Web blueprint & full DAG](https://sairmath.github.io/anderson4d_lean/blueprint/)** ·
**[GitHub-native blueprint](BLUEPRINT.md)** ·
**[Paper → Lean index](docs/PAPER_TO_LEAN.md)** ·
**[Citation](CITATION.cff)** ·
**[Apache-2.0 license](LICENSE)**

A Lean 4 + mathlib formalization of
[*The four-dimensional Anderson model: a case study for critical
SPDEs*](https://arxiv.org/abs/2607.10105) by Yu Deng and Hao Shen (2026).

The Lean theorem [Anderson4D.main_law](Anderson4D/Main/Final.lean#L71)
proves joint convergence in distribution for every finite family of Fourier
modes of the renormalized resolvent fluctuation. The result is unconditional.
The library proves the moment estimates used from Proposition 3.6.

```lean
theorem Anderson4D.main_law (M : NoiseModel) (ρ : SmoothCutoff) :
    MainLawStatement M ρ
```

For each model and cutoff there is a single positive threshold. Every positive
λ below it works for every finite list of frequency pairs, including repeated
and opposite modes. The law records both real and imaginary coordinates.
For an empty list both laws are supported on the unique empty vector.
The distribution-valued convergence in the paper also requires tightness,
which lies outside this formalization.

## Build and verify

Install [elan](https://lean-lang.org/lean4/doc/quickstart.html). Lean and
Mathlib are pinned to **v4.37.0**. Mathlib is the only direct Lake dependency.
From the repository root in a fresh checkout, run

```sh
lake exe cache get
lake build
lake env lean Verify.lean
bash scripts/release_gate.sh
```

The gate also uses Bash and Python 3. It checks that every Lean source uses
the module system and that the umbrella imports every library module. It
also checks the paper index, documentation links, blueprint declarations,
theorem signatures and axiom dependencies. The main axiom report is

```text
'Anderson4D.main_law' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent statement and proof

- [Challenge.lean](Challenge.lean) imports only Mathlib. Read the last
  section for the quantifiers and the covariance. The preceding definitions
  specify the noise, pairing counterterm, Fourier basis and random operator.
  Its Lake target is `Challenge`. The single open theorem follows the Palomar
  template and produces one expected build warning. The proof library and
  Solution have no holes and never import Challenge.
- [Solution.lean](Solution.lean) proves `Anderson4D.theorem11` from
  `main_law`. It checks that both constructions select the same paired
  intervals and give the same counterterm, operators and probability laws.
  Thus the [registered statement](Solution/Statement.lean) equals the
  library statement for each model and cutoff.
- `lake env lean --run scripts/CheckSolution.lean` uses the Lean kernel to
  replay the solution over the independent Challenge definitions, omitting
  the open theorem and checking the proof against its type.
- [comparator.json](comparator.json) lists the theorem and three permitted
  axioms. The official check uses `lake comparator --config comparator.json --json`
  in a clean Linux checkout with Bubblewrap.
- [formalization.yaml](formalization.yaml) records sources, scope, automation
  and review. [Verify.lean](Verify.lean) checks the expanded convergence
  conclusion and existence of both inputs.

## Mathematical statement

Let ξ be spatial white noise on the four-torus
𝕋<sup>4</sup> = [−π, π]<sup>4</sup>, let
ξ<sub>ε</sub> = ρ<sub>ε</sub> ∗ ξ, and set

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/readme-operator-dark.svg">
    <img src="docs/assets/readme-operator-light.svg"
         alt="L epsilon equals one minus Delta minus lambda epsilon times xi epsilon plus C epsilon; lambda epsilon equals lambda divided by the square root of the absolute value of log epsilon."
         width="520">
  </picture>
</p>

Here 𝒞<sub>ε</sub> sums the renormalization constants of orders
2, 4, …, 2⌊|log ε|⌋. For sufficiently small positive λ, the paper proves that

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/readme-field-dark.svg">
    <img src="docs/assets/readme-field-light.svg"
         alt="H epsilon of x y equals lambda epsilon inverse times the difference G epsilon of x y minus G of x y."
         width="520">
  </picture>
</p>

converges in law to a centered Gaussian field with covariance

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/readme-covariance-dark.svg">
    <img src="docs/assets/readme-covariance-light.svg"
         alt="The covariance of H at x one y one and x two y two equals two pi squared divided by two pi squared minus lambda squared, times the integral over the four-torus of G of x one minus z, G of y one minus z, G of x two minus z, and G of y two minus z."
         width="720">
  </picture>
</p>

The Lean result concerns the Fourier coefficients of this fluctuation.
It uses the explicit nonsplit pairing integrals in (3.10)–(3.12) and
restricts λ so the denominator in the covariance is positive. To define
the dilation on the torus, Lean scales a compactly supported mollifier
on ℝ⁴ and periodizes it.

On singular samples, `main_law` sets the recentered difference to zero.
Equation (1.2) sets the inverse to zero before recentering, giving −G for
the difference. For small coupling and sufficiently small ε, the probability
of a singular sample is at most 2ε². The library proves the same limit
under the paper’s convention in
[Anderson4D.main_law_paper_convention](Anderson4D/Main/SingularConvention.lean#L116).

### How the moment limits enter

In four dimensions the order of the parametrix grows like |log ε|.
The proof needs uniform bounds to remove the truncation and exact limits at
fixed orders to identify the variance. This distinction matters for researchers
studying critical random operators and renormalization.

1. The parametrix estimates give a good event on which the resolvent
   coefficients can be replaced by the truncated expansion.
2. Wick expansion turns joint moments into a finite sum over diagrams.
   Connected blocks with at least three chains and blocks with extracted
   intervals vanish after normalization. In the surviving two-chain diagrams,
   each ranked sequence of double-edge mergers contributes one leading term.
3. Counting these sequences gives the exact antidiagonal sums (3.28).
   A geometric series gives the covariance prefactor. The moment method
   and characteristic functions yield joint convergence in law.

The proof adapts the diagram analysis of Gabriel and Rosati to Deng and
Shen’s mollified noise and interval subtraction. It proves normalized limits
for fixed orders and modes in (3.26) and (3.27). The printed rate in (3.26)
is too strong for odd families. For example, at zero modes the orders
(1, 1, 2) have no full pairing of the three chains. The two cross-contractions
give a moment of 2(2π)⁴λ_ε⁴. After division by λ_ε³ this decays as
|log ε|⁻¹ᐟ², slower than |log ε|⁻¹. This rate comparison is an informal
explanation. The [proved moment interface](Anderson4D/Prop36/Statement.lean)
only needs the normalized error to tend to zero.

<a id="key-results"></a>
## Key formalized results

The table lists the load-bearing paper endpoints. The complete crosswalk,
including definitions and auxiliary lemmas, is
[PAPER_TO_LEAN](docs/PAPER_TO_LEAN.md).

| Paper result | Blueprint node | Checked Lean endpoint |
|---|---|---|
| Theorem 1.1, finite-mode law | [T-1.1](blueprint/src/chapter/main.tex#L95) | [Anderson4D.MainLawStatement](Anderson4D/Main/LawCorollary.lean#L192) → [Anderson4D.main_law](Anderson4D/Main/Final.lean#L71) |
| Proposition 3.5, bound (3.22) | [P-3.5a](blueprint/src/chapter/detparametrix.tex#L54) | [exists_r322_renormC2q_bound](Anderson4D/DetParametrix/Paper41_Renorm/R322AnalyticResidualIteration.lean#L2686) |
| Proposition 3.5, bound (3.24) | [P-3.5b-det](blueprint/src/chapter/detparametrix.tex#L71) → [P-3.5b](blueprint/src/chapter/parametrix.tex#L72) | [deterministic_second_moment_bound](Anderson4D/Main/Final.lean#L27) → [mainSecondMomentInput_of_deterministicMomentBound](Anderson4D/Main/DeterministicClosure.lean#L34) |
| Proposition 3.6, corrected limits | [P-3.6](blueprint/src/chapter/main.tex#L5) | [Anderson4D.Prop36.Extract.prop36CorrectedFamily](Anderson4D/Prop36/Extract/Complete.lean#L72) |
| Proposition 4.1 | [P-4.1](blueprint/src/chapter/continuum.tex#L69) | [proposition41](Anderson4D/Continuum/PrimitiveProposition41.lean#L208) |
| Proposition 5.6, volume estimate | [P-5.6](blueprint/src/chapter/hepp.tex#L79) | [volume_estimate](Anderson4D/HeppTree/VolumeEstimate.lean#L3510) |
| Proposition 5.7, permutation sum | [P-5.7](blueprint/src/chapter/permsum.tex#L93) | [permSum_estimate](Anderson4D/PermSum/Main.lean#L318) |
| Proposition 5.9, inductive estimate | [P-5.9](blueprint/src/chapter/permsum.tex#L80) | [inductive_estimate](Anderson4D/PermSum/Inductive.lean#L166) |
| Proposition 5.10, single-scale estimate | [P-5.10](blueprint/src/chapter/permsum.tex#L65) | [singleScale_estimate](Anderson4D/PermSum/SingleScale.lean#L546) |

## Important files

| Path | Purpose |
|---|---|
| [BLUEPRINT.md](BLUEPRINT.md) | GitHub-rendered proof architecture, full DAG, and node directory |
| [blueprint/src/](blueprint/src/) | normative leanblueprint mathematical statements and `\uses`/`\lean` annotations |
| [docs/PAPER_TO_LEAN.md](docs/PAPER_TO_LEAN.md) | exact paper-number ↔ public Lean declaration crosswalk |
| [docs/PAPER_MAP.md](docs/PAPER_MAP.md) | stable node IDs and mathematical dependencies |
| [docs/DESIGN.md](docs/DESIGN.md) | formalization scope, normalization, and architecture decisions |
| [docs/PAPER_NOTES.md](docs/PAPER_NOTES.md) | localized notes on the arXiv v1 text and formalization choices |
| [docs/R324_PAPER_PROOF.md](docs/R324_PAPER_PROOF.md) | detailed correspondence for the delicate proof of (3.24) |
| [umbrella `Anderson4D.lean`](Anderson4D.lean) | exhaustive root import for the complete checked library |
| [Anderson4D/Main/Final.lean](Anderson4D/Main/Final.lean) | deterministic bound and unconditional theorem |
| [Anderson4D/](Anderson4D/) | Lean source tree |
| [scripts/release_gate.sh](scripts/release_gate.sh) | aggregate release/trust audit |

Source directories follow the paper: `Combinatorics/`, `HeppTree/`, and
`PermSum/` contain the discrete core; `Continuum/` and `DetParametrix/`
contain Sections 3--5; `Probability/` and `Parametrix/` contain the random
layer. The moment limits are proved in `Prop36/` and applied in `Main/`.

## Rendering the blueprint

The mathematical blueprint is maintained under [blueprint/src](blueprint/src).
Use `python3 scripts/check_blueprint.py` after building Lean to check its
declaration links. Optional HTML rendering uses `leanblueprint web` and the
packages in [requirements-docs.txt](requirements-docs.txt).

## References

- Y. Deng and H. Shen, *The four-dimensional Anderson model: a case study for
  critical SPDEs*, [arXiv:2607.10105](https://arxiv.org/abs/2607.10105).
- S. Gabriel and T. Rosati, *Fluctuations in the weakly coupled 4D Anderson
  Hamiltonian*, [arXiv:2602.22509](https://arxiv.org/abs/2602.22509).

## Authors and citation

**Peter Liang** is the author and maintainer of this formalization. He set
the goal, rules and priorities and decided disputed questions. AI agents
wrote the Lean code. Liang did not write the proofs or review them line by
line. Please cite both the [software](CITATION.cff) and the paper by
**Yu Deng and Hao Shen**.

The first public release of this repository, in August 2026, assumed
Proposition 3.6 with the printed rate in (3.26), which is too strong for odd
families. The note on this formalization in version 2 of the arXiv paper
describes that release. The current version drops this hypothesis and proves
the corrected limits described above.

Earlier OpenAI GPT models worked on the conditional result through the Codex
CLI. Their exact versions were not recorded. Astra (`gpt-6.3-astra`, Codex
CLI) wrote most of the new Lean code, including the moment arguments that
remove the hypothesis from the earlier result. Claude Opus 5.5 wrote the
initial Proposition 3.6 files, fixed issues in the Lean and Mathlib v4.37.0
port and audited proof milestones. Astra and Gemini 4 Neon reviewed the
proof plan and source papers. Gemini's work through Antigravity was read-only.

Lean's kernel checks the proof. Comparator checks that the Solution proves
the Challenge statement using only the three permitted axioms. Readers can
assess the match to the paper in [Challenge.lean](Challenge.lean), especially
the definitions of the counterterm and the final convergence statement.
AI models audited this correspondence. The [automation and review
record](formalization.yaml) details their roles and the differences from
the paper. No human peer review of the Lean proofs is claimed.

## License

This project is licensed under the [Apache License 2.0](LICENSE).
