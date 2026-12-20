# PAPER_TO_LEAN — paper numbers ↔ public Lean declarations

This is the exact reader index for
[Deng--Shen, arXiv:2607.10105v1](https://arxiv.org/pdf/2607.10105v1). It records
the public declaration names; source links point at the corresponding
definitions.

<a id="scope"></a>
## Scope and sources of truth

Theorem 1.1 for finite families is
[Anderson4D.main_law](../Anderson4D/Main/Final.lean#L71).
It applies the conditional reduction
[Anderson4D.main_conditional_law](../Anderson4D/Main/Final.lean#L58)
to the proved [Anderson4D.Prop36.Extract.prop36CorrectedFamily](../Anderson4D/Prop36/Extract/Complete.lean#L72).
The quantitative errors in (3.26) and (3.27) are replaced by normalized
limits. See [the moment interface](DESIGN.md#moment-interface).

The navigation documents have deliberately different jobs:

| Document | Authoritative for |
|---|---|
| [DESIGN.md](DESIGN.md) | scope, architecture, and formalization policy |
| [PAPER_MAP.md](PAPER_MAP.md) | stable node IDs, paper-level dependencies, and naming |
| **PAPER_TO_LEAN.md** | exact paper number ↔ public declaration links |
| [PAPER_INDEX.md](PAPER_INDEX.md) | generated, coarse `Paper:`-tag inventory for every module |
| [blueprint source](../blueprint/src/content.tex) | mathematical statements and dependency DAG |
| [PAPER_NOTES.md](PAPER_NOTES.md) | explicit formalization conventions for local readings of arXiv v1 |

<a id="how-to-read"></a>
## How to read the tables

- “Paper” gives the definition, lemma, proposition, step, or formula range in
  v1. Formula ranges group adjacent lines that share one formal interface.
- Blueprint DAG nodes link to their exact TeX statements.  The proof-range
  map-only IDs `R-5.7pf`, `R-5.9pf`, and `R-5.10pf` instead link to their
  `PAPER_MAP` rows because they organize proof ranges rather than standalone
  blueprint statements.
- “Lean” names a public declaration, not merely an implementation file.
  Names are namespace-qualified where that prevents ambiguity.
- `#L` fragments are conveniences, not identities: if later edits move a
  line, search the linked file for the displayed declaration name.

<a id="paper-section-1"></a>
## §1 — statement and toy model

| Paper | Node | Role | Lean |
|---|---|---|---|
| (1.2) | [I-36-paper](../blueprint/src/chapter/main.tex#L114) | singular probability and convergence with zero inverse on singular samples | [Anderson4D.singular_probability_bound](../Anderson4D/Main/SingularConvention.lean#L31), [Anderson4D.main_law_paper_convention](../Anderson4D/Main/SingularConvention.lean#L116) |
| (1.14)–(1.15) | [T-toy](../blueprint/src/chapter/permsum.tex#L25) | warm-up permutation estimate | [Anderson4D.toy_permSum_bound](../Anderson4D/PermSum/Toy.lean#L627) |
| Theorem 1.1 | [T-1.1](../blueprint/src/chapter/main.tex#L95) | unconditional finite-vector convergence in distribution | [Anderson4D.MainStatement](../Anderson4D/Main/Theorem.lean#L60), [Anderson4D.MainConditional](../Anderson4D/Main/Theorem.lean#L75), [Anderson4D.MainLawStatement](../Anderson4D/Main/LawCorollary.lean#L192), [Anderson4D.mainLawStatement_of_mainStatement](../Anderson4D/Main/LawCorollary.lean#L203), [Anderson4D.mainConditionalLaw_of_mainConditional](../Anderson4D/Main/LawCorollary.lean#L288), [Anderson4D.main_conditional](../Anderson4D/Main/Final.lean#L47), [Anderson4D.main_conditional_law](../Anderson4D/Main/Final.lean#L58), [Anderson4D.main_law](../Anderson4D/Main/Final.lean#L71) |

<a id="paper-section-2"></a>
## §2 — preliminaries

| Paper | Node | Role | Lean |
|---|---|---|---|
| Definition 2.1 | [D-E](../blueprint/src/chapter/continuum.tex#L6) | symmetry class on Euclidean and torus kernels | [Anderson4D.MemEClassR4](../Anderson4D/Continuum/Basic.lean#L76), [Anderson4D.MemEClassT4](../Anderson4D/Continuum/Basic.lean#L81), [Anderson4D.SmoothCutoff](../Anderson4D/Continuum/Basic.lean#L133) |
| Definition 2.2 | [D-pair](../blueprint/src/chapter/combinatorics.tex#L7) | partial pairings and paired/single sites | [Anderson4D.PartialPairing](../Anderson4D/Combinatorics/Pairing.lean#L48) |
| Definition 2.3 | [D-int](../blueprint/src/chapter/combinatorics.tex#L17) | fully paired intervals and primitivity | [Anderson4D.IsFullyPairedOn](../Anderson4D/Combinatorics/Pairing.lean#L317), [Anderson4D.IsPrimitive](../Anderson4D/Combinatorics/Pairing.lean#L415) |
| (2.3)–(2.4) | [P-wick](../blueprint/src/chapter/probability.tex#L49) | Wick pairing sum and chaos-product bridge | [Anderson4D.NoiseModel.integral_xiEpsProduct_eq_wickPairingSum](../Anderson4D/Probability/MollifiedWickLaw.lean#L196), [Anderson4D.wickAt_eq_chaosProjProduct](../Anderson4D/Parametrix/WickAtBridge.lean#L219) |

<a id="paper-section-3"></a>
## §3 — parametrix construction and main reduction

| Paper | Node | Role | Lean |
|---|---|---|---|
| (3.1)–(3.2) | [D-Kdet](../blueprint/src/chapter/detparametrix.tex#L7) | deterministic profile integrand | [Anderson4D.detIntegrand](../Anderson4D/DetParametrix/Core/Kernels.lean#L110) |
| (3.1)–(3.2) | [D-Im](../blueprint/src/chapter/parametrix.tex#L7) | Wick factors and random kernels | [Anderson4D.wickAt](../Anderson4D/Parametrix/Random.lean#L42), [Anderson4D.randIntegrand](../Anderson4D/Parametrix/Random.lean#L52), [Anderson4D.randRI](../Anderson4D/Parametrix/Random.lean#L60) |
| Definition 3.1; (3.3)–(3.5) | [D-RI](../blueprint/src/chapter/detparametrix.tex#L18) | renormalized deterministic kernel | [Anderson4D.detRIkernel](../Anderson4D/DetParametrix/Core/Renormalized.lean#L247) |
| Proposition 3.2; (3.6)–(3.7) | [P-3.2](../blueprint/src/chapter/detparametrix.tex#L27) | recursive/closed-form and difference-factor identities | [Anderson4D.raw_sub_counterterm_eq_difference](../Anderson4D/DetParametrix/Core/Renormalized.lean#L65), [Anderson4D.detRIkernel_eq_prod](../Anderson4D/DetParametrix/Core/Renormalized.lean#L307) |
| (3.8)–(3.11) | [D-C2q](../blueprint/src/chapter/detparametrix.tex#L38) | deterministic integrals and renormalization constants | [Anderson4D.detJ](../Anderson4D/DetParametrix/Core/Kernels.lean#L182), [Anderson4D.renormC2q](../Anderson4D/DetParametrix/Core/Kernels.lean#L216), [Anderson4D.renormCEps](../Anderson4D/DetParametrix/Core/Kernels.lean#L223) |
| Proposition 3.3; (3.12) | [P-3.3](../blueprint/src/chapter/detparametrix.tex#L48) | closed product formula for the constant integrand | [Anderson4D.renormJ_eq_prod](../Anderson4D/DetParametrix/Core/Constants.lean#L217) |
| (3.13)–(3.15) | [D-para](../blueprint/src/chapter/parametrix.tex#L17) | random parametrix and operator coefficients | [Anderson4D.parametrixP](../Anderson4D/Parametrix/Random.lean#L70), [Anderson4D.neumannCoeff](../Anderson4D/Parametrix/Random.lean#L95), [Anderson4D.operatorModeCoeffH](../Anderson4D/Parametrix/Operators.lean#L52), [Anderson4D.measurableFredholmRecenteredInverse](../Anderson4D/Parametrix/FredholmCoefficientBridge.lean#L84), [Anderson4D.measurableFredholmModeHcoeff](../Anderson4D/Parametrix/FredholmCoefficientBridge.lean#L123) |
| Proposition 3.4; (3.16)–(3.19) | [P-3.4](../blueprint/src/chapter/parametrix.tex#L39) | graded parametrix identity | [Anderson4D.PartialPairing.xi_comp_parametrix](../Anderson4D/Parametrix/IdentityGradedComparison.lean#L266), [Anderson4D.PartialPairing.ae_parametrixGradedCoefficientAgreement](../Anderson4D/Parametrix/IdentityAECoefficientClosure.lean#L1301) |
| (3.20)–(3.21) | [P-err](../blueprint/src/chapter/parametrix.tex#L58) | left/right preconditioned error identities | [Anderson4D.PartialPairing.leftPreconditionedParametrixAction_eq_green_add_remainder_of_ledger](../Anderson4D/Parametrix/IdentityGradedComparison.lean#L292), [Anderson4D.PartialPairing.rightPreconditionedParametrixAction_eq_green_add_remainder_of_ledger](../Anderson4D/Parametrix/IdentityGradedComparison.lean#L321) |
| (3.22) | [P-3.5a](../blueprint/src/chapter/detparametrix.tex#L54) | bound on each renormalization constant | [Anderson4D.R322AnalyticResidualPrefix.exists_r322_renormC2q_bound](../Anderson4D/DetParametrix/Paper41_Renorm/R322AnalyticResidualIteration.lean#L2686) |
| (3.23) | [I-torus](../blueprint/src/chapter/continuum.tex#L14) | paper-normalized torus Fourier coefficient | [Anderson4D.paperKernelCoeff_eq_volume_sq_smul_normalized](../Anderson4D/Continuum/TorusFourier.lean#L634) |
| (3.24), deterministic half | [P-3.5b-det](../blueprint/src/chapter/detparametrix.tex#L71) | deterministic pairing-sum bound | [Anderson4D.SmoothCutoff.exists_r324PaperHighWholeSeriesWeightedMajorantBound](../Anderson4D/DetParametrix/Paper42_Moment/R324PaperWholeSeriesHighProducer.lean#L3143), [Anderson4D.deterministic_second_moment_bound](../Anderson4D/Main/Final.lean#L27) |
| (3.24), random half | [P-3.5b](../blueprint/src/chapter/parametrix.tex#L72) | Wick reduction and coefficient second moment | [Anderson4D.NoiseModel.wickAtSecondMomentLaw](../Anderson4D/Parametrix/MollifiedWickSecondMoment.lean#L31), [Anderson4D.parametrix_coeff_bound](../Anderson4D/Parametrix/MomentBounds.lean#L513) |
| (3.25), (3.28) | [D-limit](../blueprint/src/chapter/main.tex#L40) | four-point coefficient and Gaussian quadratic form | [Anderson4D.fourPointHCoeff](../Anderson4D/Continuum/FourPointCoefficient.lean#L29), [Anderson4D.limitVar](../Anderson4D/Main/GaussianLimit.lean#L76) |
| Prop. 3.6 | [D-36-diagram](../blueprint/src/chapter/prop36.tex#L9) | Chain diagrams, admissibility and ranked histories | [Anderson4D.Prop36.ChainDiagram](../Anderson4D/Prop36/Diagram.lean#L47), [Anderson4D.Prop36.diagramValue](../Anderson4D/Prop36/MomentDiagram.lean#L120) |
| Prop. 3.6 | [P-36-moment](../blueprint/src/chapter/prop36.tex#L30) | Finite product expansion and coefficient regularity | [Anderson4D.Prop36.integral_prod_pmCoeff](../Anderson4D/Prop36/Moment.lean#L56), [Anderson4D.Prop36.coefficient_regularity](../Anderson4D/Prop36/Moment.lean#L45) |
| (3.28) | [P-36-table](../blueprint/src/chapter/prop36.tex#L51) | History count and antidiagonal sums | [Anderson4D.Prop36.sum_twoChainHistorySum](../Anderson4D/Prop36/HistoryCount.lean#L323), [Anderson4D.Prop36.coeffTable](../Anderson4D/Prop36/Table.lean#L35) |
| (3.26)–(3.27) | [P-36-admissible](../blueprint/src/chapter/prop36.tex#L81) | Admissible pairs and decay for larger connected components | [Anderson4D.Prop36.pairLimits](../Anderson4D/Prop36/Asymp/PairLimits.lean#L156), [Anderson4D.Prop36.tendsto_historyMass](../Anderson4D/Prop36/Asymp/PairLimits.lean#L97), [Anderson4D.Prop36.higher_limit](../Anderson4D/Prop36/LimitAssembly.lean#L39) |
| (3.26)–(3.27) | [P-36-extract](../blueprint/src/chapter/prop36.tex#L120) | Decay for connected diagrams with extracted intervals | [Anderson4D.Prop36.Extract.extractionLimits](../Anderson4D/Prop36/Extract/Complete.lean#L69), [Anderson4D.Prop36.Extract.survivorReduction](../Anderson4D/Prop36/Extract/Complete.lean#L66) |
| Proposition 3.6; (3.26)–(3.28) | [P-3.6](../blueprint/src/chapter/main.tex#L5) | normalized Wick and covariance limits, exact coefficient sums | [Anderson4D.Prop36Corrected](../Anderson4D/Prop36/Statement.lean#L53), [Anderson4D.Prop36.covariance_limit](../Anderson4D/Prop36/Corrected.lean#L28), [Anderson4D.Prop36.wick_limit](../Anderson4D/Prop36/Corrected.lean#L34), [Anderson4D.Prop36.Extract.prop36CorrectedFamily](../Anderson4D/Prop36/Extract/Complete.lean#L72), [Anderson4D.Prop36.normalized_product_limit](../Anderson4D/Prop36/Corrected.lean#L40) |
| §3.4 Step 1; (3.30)–(3.33) | [P-L2](../blueprint/src/chapter/parametrix.tex#L84) | kernel/operator and good-event construction | [Anderson4D.MainGoodEvent.nonempty_fixedModeGoodEventData_of_deterministic_bounds](../Anderson4D/Main/GoodEventConstruction.lean#L302), [Anderson4D.mainSecondMomentInput_of_deterministicMomentBound](../Anderson4D/Main/DeterministicClosure.lean#L34) |
| §3.4 Step 2; (3.34) | [P-red](../blueprint/src/chapter/main.tex#L57) | replace full resolvent modes by the controlled parametrix | [Anderson4D.Prop36.tendsto_fullResolventChar_of_second_moment_and_goodEvent](../Anderson4D/Main/GoodEventCharacteristic.lean#L205) |
| §3.4 Step 3; (3.35)–(3.39) | [P-mom](../blueprint/src/chapter/main.tex#L73) | fixed truncation, Gaussian moments, and geometric tail | [Anderson4D.Prop36.tendsto_fixedTruncationCharFun](../Anderson4D/Main/FixedTruncationGaussian.lean#L548), [Anderson4D.Prop36.tendsto_fullParametrixChar_of_geometric_second_moment_bound](../Anderson4D/Main/GeometricTruncation.lean#L235), [Anderson4D.tsum_prop36EvenTerms_eq_limitPrefactor](../Anderson4D/Main/MomentAssembly.lean#L224) |

<a id="paper-section-4"></a>
## §4 — reduction to primitive estimates

| Paper | Node | Role | Lean |
|---|---|---|---|
| (4.1) | [I-green](../blueprint/src/chapter/continuum.tex#L26) | Green kernel, Fourier coefficient, and singular bounds | [Anderson4D.greenFn](../Anderson4D/Continuum/GreenFunction.lean#L48), [Anderson4D.paperFourierCoeff_greenFn](../Anderson4D/Continuum/GreenFourier.lean#L655), [Anderson4D.greenFn_memE](../Anderson4D/Continuum/GreenBounds.lean#L509) |
| Proposition 4.1; (4.2)–(4.4) | [P-4.1](../blueprint/src/chapter/continuum.tex#L69) | primitive-pairing estimates, with and without insertion | [Anderson4D.proposition41_at_truncation](../Anderson4D/Continuum/PrimitiveProposition41.lean#L180), [Anderson4D.proposition41](../Anderson4D/Continuum/PrimitiveProposition41.lean#L208) |
| §4.1; (4.5)–(4.15) | [R-322](../blueprint/src/chapter/detparametrix.tex#L61) | interval removals and the (3.22) reduction | [Anderson4D.R322AnalyticResidualPrefix.exists_r322RenormFiberReductionOutputAE](../Anderson4D/DetParametrix/Paper41_Renorm/R322AnalyticResidualIteration.lean#L2470), [Anderson4D.R322AnalyticResidualPrefix.exists_r322_renormC2q_bound](../Anderson4D/DetParametrix/Paper41_Renorm/R322AnalyticResidualIteration.lean#L2686) |
| §4.2; (4.16)–(4.20) | [R-324](../blueprint/src/chapter/detparametrix.tex#L80) | signed two-half reduction, endpoint cases, and total-frequency decay | [Anderson4D.R324WithinHalfResidualPrefix.exists_r324PaperResidualEndpointWeightedMajorantBound](../Anderson4D/DetParametrix/Paper42_Moment/R324PaperResidualEndpointPatternProducer.lean#L179), [Anderson4D.exists_r324PaperFullEndpointZeroShiftWeightedMajorantBound](../Anderson4D/DetParametrix/Paper42_Moment/R324PaperFullFullZeroShiftProducer.lean#L482), [Anderson4D.SmoothCutoff.exists_r324PaperHighWholeSeriesWeightedMajorantBound](../Anderson4D/DetParametrix/Paper42_Moment/R324PaperWholeSeriesHighProducer.lean#L3143) |

<a id="step-4b"></a>
### §4.2 Step 4(B): paper route and Lean route

The paper uses a first-large/high-slot argument to obtain the
`<ε²(α+β)>⁻⁸` factor in (4.16)–(4.20).  Lean proves the same required decay
while retaining the complete signed family:

1. retain the complete signed open series through all interval removals;
2. translate the common surviving left half and identify the Fourier
   coefficient of the **whole** cross-covariance family via
   [Anderson4D.R324WithinHalfResidualPrefix.r324CommonLeftFourierCoefficient](../Anderson4D/DetParametrix/Paper42_Moment/R324PaperEndpointCommonLeftFourier.lean#L260);
3. choose a nonzero coordinate of the external frequency and apply the
   [eight-fold periodic integration-by-parts bound](../Anderson4D/Continuum/PeriodicFourierIBPIteration.lean#L190) to the complete product; the cross-family estimate is
   [Anderson4D.norm_fourierCoeffOn_r324MomentCrossCommonLeftCoordLineC_le](../Anderson4D/DetParametrix/Paper42_Moment/R324ResidualCommonLeftFourier.lean#L212);
4. take the first norm only after Fourier extraction, then reassemble the
   signed series in
   [Anderson4D.SmoothCutoff.exists_r324PaperHighWholeSeriesWeightedMajorantBound](../Anderson4D/DetParametrix/Paper42_Moment/R324PaperWholeSeriesHighProducer.lean#L3143).

Thus the paper and Lean reach the same
`<ε²(α+β)>⁻⁸` decay conclusion by different proof organizations: the paper
uses a first-large/high slot, while Lean uses the whole-series common-left
Fourier coefficient.  The detailed correspondence, including Step 4(A), is
recorded in [R324_PAPER_PROOF](R324_PAPER_PROOF.md#step-4-frequency-decay).

<a id="paper-section-5"></a>
## §5 — proof of Proposition 4.1

| Paper | Node | Role | Lean |
|---|---|---|---|
| §5.1; (5.1)–(5.5) | [R-51](../blueprint/src/chapter/continuum.tex#L58) | discretization and primitive integral reduction | [Anderson4D.pairedCellConstraints_of_covariance_ne_zero](../Anderson4D/Continuum/Discretization.lean#L478), [Anderson4D.sum_primitiveInsertedIntegrand_lintegral_le_r51GlobalDecayBound](../Anderson4D/Continuum/PrimitiveEndpointPeriodic.lean#L1532) |
| Definitions 5.1, 5.3 | [D-hepp](../blueprint/src/chapter/hepp.tex#L8) | plane trees, markings, multiplicities, automorphisms | [Anderson4D.PlaneTree](../Anderson4D/HeppTree/Basic.lean#L34), [Anderson4D.PlaneTree.HeppMarking](../Anderson4D/HeppTree/Basic.lean#L432), [Anderson4D.PlaneTree.Multiplicities](../Anderson4D/HeppTree/Basic.lean#L442) |
| Lemma 5.2 | [L-5.2](../blueprint/src/chapter/combinatorics.tex#L31) | exponential tree count | [Anderson4D.PlaneTree.key_injective](../Anderson4D/HeppTree/Basic.lean#L499), [Anderson4D.PlaneTree.card_validTreesAtMost_le](../Anderson4D/Combinatorics/TreeCountReal.lean#L241) |
| Definition 5.4 | [D-adm](../blueprint/src/chapter/hepp.tex#L27) | admissible realization | [Anderson4D.IsAdmissible](../Anderson4D/HeppTree/Admissible.lean#L163), [Anderson4D.Realizes](../Anderson4D/HeppTree/Admissible.lean#L176) |
| Lemma 5.5 | [L-5.5](../blueprint/src/chapter/hepp.tex#L39) | existence of a realizing marked tree | [Anderson4D.rdec_exists_realizing_marked_tree](../Anderson4D/HeppTree/Decomposition.lean#L995), [Anderson4D.exists_realizing_tree](../Anderson4D/HeppTree/Decomposition.lean#L1050) |
| (5.6)–(5.11) | [R-decomp](../blueprint/src/chapter/hepp.tex#L50) | Hepp-tree incidence and lattice-chain decomposition | [Anderson4D.latticeChainSum_le_treeSum](../Anderson4D/HeppTree/Decomposition.lean#L1342), [Anderson4D.sum_eq_sum_paired_tree_incidence_div](../Anderson4D/HeppTree/PairedIncidence.lean#L206) |
| (5.12)–(5.14), Proposition 5.6 | [P-5.6](../blueprint/src/chapter/hepp.tex#L79) | volume estimate | [Anderson4D.volume_estimate](../Anderson4D/HeppTree/VolumeEstimate.lean#L3510) |
| (5.15), Proposition 5.7 | [P-5.7](../blueprint/src/chapter/permsum.tex#L93) | final permutation-sum estimate | [Anderson4D.PermSumEstimate](../Anderson4D/PermSum/Statements.lean#L185), [Anderson4D.permSum_estimate](../Anderson4D/PermSum/Main.lean#L318) |
| (5.16)–(5.17) | [R-4.1pf](../blueprint/src/chapter/permsum.tex#L106) | lattice-level assembly of Proposition 4.1 from Propositions 5.6 and 5.7 | [Anderson4D.primitive_lattice_estimate](../Anderson4D/Continuum/PrimitiveFinalAssembly.lean#L1725), [Anderson4D.exists_uniform_primitiveKernelBounds_ge_two](../Anderson4D/Continuum/PrimitiveHigherBound.lean#L31) |
| §5.3; (5.18)–(5.29) | [P-5.6](../blueprint/src/chapter/hepp.tex#L79) | proof of the volume estimate | [Anderson4D.volume_estimate](../Anderson4D/HeppTree/VolumeEstimate.lean#L3510) |
| Definitions/interfaces around (5.30) | [D-ledger](../blueprint/src/chapter/permsum.tex#L7) | words and the factorial ledger | [Anderson4D.validWords](../Anderson4D/PermSum/Words.lean#L437), [Anderson4D.wordSum](../Anderson4D/PermSum/Words.lean#L486), [Anderson4D.paperSum](../Anderson4D/PermSum/Words.lean#L491) |
| Definition 5.8; (5.31) | [D-leaf](../blueprint/src/chapter/permsum.tex#L55) | simple/compound leaves and gamma invariants | [Anderson4D.compoundLeaves](../Anderson4D/HeppTree/Leaves.lean#L13), [Anderson4D.simpleLeaves](../Anderson4D/HeppTree/Leaves.lean#L16), [Anderson4D.gamma2](../Anderson4D/HeppTree/Leaves.lean#L23) |
| (5.32)–(5.33), Proposition 5.9 | [P-5.9](../blueprint/src/chapter/permsum.tex#L80) | inductive estimate | [Anderson4D.InductiveEstimate](../Anderson4D/PermSum/Statements.lean#L222), [Anderson4D.inductive_estimate](../Anderson4D/PermSum/Inductive.lean#L166) |
| (5.34)–(5.37) | [R-5.7pf](PAPER_MAP.md#node-r-5-7pf) | derivation of Proposition 5.7 | [Anderson4D.permSum_estimate](../Anderson4D/PermSum/Main.lean#L318) |
| (5.38)–(5.39), Proposition 5.10 | [P-5.10](../blueprint/src/chapter/permsum.tex#L65) | single-scale estimate | [Anderson4D.SingleScaleEstimate](../Anderson4D/PermSum/Statements.lean#L260), [Anderson4D.singleScale_estimate](../Anderson4D/PermSum/SingleScale.lean#L546) |
| (5.40)–(5.48) | [R-5.9pf](PAPER_MAP.md#node-r-5-9pf) | collapse/induction closing Proposition 5.9 | [Anderson4D.inductive_estimate](../Anderson4D/PermSum/Inductive.lean#L166) |
| Definition 5.11; (5.49) | [D-5.11](../blueprint/src/chapter/combinatorics.tex#L46) | lacunary families | [Anderson4D.Lacunary](../Anderson4D/Combinatorics/BinomialBounds.lean#L86) |
| Lemma 5.12; (5.50)–(5.54) | [L-5.12](../blueprint/src/chapter/combinatorics.tex#L52) | binomial and multinomial estimates | [Anderson4D.choose_le_pow_mul_pow](../Anderson4D/Combinatorics/BinomialBounds.lean#L40), [Anderson4D.multinomial_le_pow_of_lacunary](../Anderson4D/Combinatorics/BinomialBounds.lean#L423) |
| Lemma 5.13; (5.55)–(5.57) | [L-5.13](../blueprint/src/chapter/combinatorics.tex#L67) | sequence-counting sums | [Anderson4D.sum_min_two_rpow_le](../Anderson4D/Combinatorics/SequenceCount.lean#L369), [Anderson4D.sum_min_ratio_pow_le](../Anderson4D/Combinatorics/SequenceCount.lean#L585) |
| Lemma 5.14; (5.58)–(5.67) | [L-5.14](../blueprint/src/chapter/permsum.tex#L39) | bilinear cluster bound | [Anderson4D.bilinear_cluster_bound](../Anderson4D/PermSum/LocalRefined.lean#L1353) |
| (5.68)–(5.98) | [R-5.10pf](PAPER_MAP.md#node-r-5-10pf) | proof of the single-scale estimate | [Anderson4D.singleScale_estimate](../Anderson4D/PermSum/SingleScale.lean#L546) |

<a id="infrastructure"></a>
## Infrastructure nodes used across sections

| Node | Lean entry points |
|---|---|
| [I-torus](../blueprint/src/chapter/continuum.tex#L14) | [Anderson4D.torusFourierBasis](../Anderson4D/Continuum/TorusFourier.lean#L384), [Anderson4D.paperKernelCoeff_eq_volume_sq_smul_normalized](../Anderson4D/Continuum/TorusFourier.lean#L634) |
| [I-noise](../blueprint/src/chapter/probability.tex#L6) | [Anderson4D.NoiseModel](../Anderson4D/Probability/Noise.lean#L39), [Anderson4D.NoiseModel.xiEps](../Anderson4D/Probability/Noise.lean#L72) |
| [I-isserlis](../blueprint/src/chapter/probability.tex#L26) | [Anderson4D.NoiseModel.integral_coordinateProduct_eq_wickPairingSum](../Anderson4D/Probability/NoiseIsserlis.lean#L304) |
| [I-chaos](../blueprint/src/chapter/probability.tex#L40) | [Anderson4D.partialPairingChaosWeight_eq_pairProduct_mul_wickPolynomial](../Anderson4D/Probability/ChaosDecomposition.lean#L59) |
| [I-gaussmm](../blueprint/src/chapter/probability.tex#L64) | [Anderson4D.Prop36.tendsto_fixedTruncationRealMoment](../Anderson4D/Main/FixedTruncationGaussian.lean#L447), [Anderson4D.Prop36.tendsto_fixedTruncationCharFun](../Anderson4D/Main/FixedTruncationGaussian.lean#L548) |
| [I-weakconv](../blueprint/src/chapter/probability.tex#L78) | [Anderson4D.TendstoInDistribution.tendsto_charFun_integral](../Anderson4D/Probability/WeakConvGlue.lean#L65), [Anderson4D.ProbabilityMeasure.tendsto_of_filter_tendsto_charFun](../Anderson4D/Main/LawCorollary.lean#L147) |
| [I-l2op](../blueprint/src/chapter/parametrix.tex#L97) | [Anderson4D.paperKernelCoeff_eq_volume_mul_inner_of_action](../Anderson4D/Parametrix/L2KernelBridge.lean#L52), [Anderson4D.fredholmModeHcoeff_eq_inverseGreen](../Anderson4D/Parametrix/FredholmCoefficientBridge.lean#L278), [Anderson4D.fredholmModeHcoeff_eq_modeHcoeff_of_norm_lt_one](../Anderson4D/Parametrix/FredholmCoefficientBridge.lean#L300) |
| [I-singconv](../blueprint/src/chapter/continuum.tex#L46) | [Anderson4D.integrable_invSqKer](../Anderson4D/Continuum/SingularConv.lean#L328), [Anderson4D.binary_conv_invSqKer_le](../Anderson4D/Continuum/SingularConv.lean#L1196), [Anderson4D.triple_conv_invSqKer_le](../Anderson4D/Continuum/SingularConv.lean#L1683) |
| [I-cayley](../blueprint/src/chapter/hepp.tex#L66) | [Anderson4D.parentCode_one_add_bound_real](../Anderson4D/ForMathlib/WeightedCayley.lean#L119), [Anderson4D.weightedCayley_le_of_parent_injection](../Anderson4D/ForMathlib/WeightedCayley.lean#L145) |

<a id="reverse-lookup"></a>
## Lean → paper reverse lookup

For a declaration not listed above:

1. open the generated [PAPER_INDEX.md](PAPER_INDEX.md) and search its file
   name; a `Paper:` tag gives the coarse node assignment;
2. follow that node to [PAPER_MAP.md](PAPER_MAP.md) for its paper dependency
   role;
3. use this file for the exact public endpoint.

Regenerate the coarse inventory with `python3 scripts/paper_index.py`; validate
this document's paths, anchors, line fragments, and displayed Lean declaration
names with `python3 scripts/check_doc_links.py`.
