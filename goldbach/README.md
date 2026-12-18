# Goldbach · Lean contribution archive

[Bibliography](../bibliography/goldbach.md) · [Cite individual commits](commits.bib) · [Upstream license](lean/LICENSE)

This is a source archive of 57 `Verify` commits credited to `woainiaki13` in the public Goldbach project. The 387 Lean files were matched byte for byte to their upstream commit versions. They are **not** a standalone Lake project. To reproduce a task, use its linked upstream commit and its own toolchain, manifest and project dependencies. The archive does not claim a fresh build of the entire upstream project.

The Git author identifies the contributor of a verification task, not necessarily the originator of the mathematics. Preserve individual source headers and their credits. For example:

- [#66](lean/Conjectures/Erdos/P66.lean), [#1035](lean/Conjectures/Erdos/P1035.lean) and [#840](lean/Conjectures/Erdos/P840.lean) refer to earlier work; see the [source list](../bibliography/goldbach.md).
- [#811](lean/Conjectures/Erdos/P811V2.lean) concerns the rainbow six-cycle for sufficiently large balanced six-colourings, not a classification of all graphs. Two earlier records are listed in the bibliography.

## 核验任务索引

按作者和提交标题从上游 Git 历史提取，日期为提交作者日期。点击任务查看当时的入口文件或上游提交。`lean/` 保留上游文件内容和[许可证](lean/LICENSE)；各文件的署名与引用以源码为准。复核时请在对应上游提交的 `lean/` 目录中使用其锁定依赖运行 `lake env lean Conjectures/…/文件名.lean`。本档案仅收录贡献文件，未打包完整依赖环境。

### Erdos（25）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-14 | [L-erdos-stoll86-product-tail](lean/Conjectures/Erdos/Stoll86ProductTail.lean) | [`cd21416c2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cd21416c2bc85ca9d961e65250e96f0a1684e546) |
| 2026-12-14 | [L-erdos-p811-v2](lean/Conjectures/Erdos/P811V2.lean) | [`555dbd733`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/555dbd733cae9d68b1e7a3f973b1db120729a4dd) |
| 2026-12-14 | [L-erdos-skolem-sample-height](lean/Conjectures/Erdos/SkolemSampleHeight.lean) | [`ca0f87b13`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ca0f87b13f173705513324d6dc7c2b14e27e9e63) |
| 2026-12-13 | [L-erdos-p840](lean/Conjectures/Erdos/P840.lean) | [`ef92f3cbd`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ef92f3cbdf5133fd3590932282725dc4e4e94db3) |
| 2026-12-13 | [L-erdos-p66](lean/Conjectures/Erdos/P66.lean) | [`02ea019cc`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/02ea019cccc6bd4127a1aa5608c83349a3331305) |
| 2026-12-13 | [L-erdos-p1035](lean/Conjectures/Erdos/P1035.lean) | [`756917332`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/756917332825c48bd0b0e017534810572c84fb3b) |
| 2026-12-13 | [L-erdos-e1191-separated-lag-mass-transfer](lean/Conjectures/Erdos/E1191SeparatedLagMassTransfer.lean) | [`55c704791`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/55c704791812276b9d5722a858a457fc90c9cfed) |
| 2026-12-13 | [L-erdos-tuza-separated-cycle-anchors](lean/Conjectures/Erdos/TuzaSeparatedCycleAnchors.lean) | [`0dd2be3b5`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0dd2be3b58dc5727aa3b79a3bb2c1cb8eeecda1f) |
| 2026-12-13 | [L-erdos-tuza-complete-specified-triple](lean/Conjectures/Erdos/TuzaCompleteSpecifiedTriple.lean) | [`02fd5a50b`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/02fd5a50b6bc107e8c30d3a15bd47a8bfbc42a35) |
| 2026-12-13 | [L-erdos-e1191-joint-residue-prefix-obstruction](lean/Conjectures/Erdos/E1191JointResiduePrefixObstruction.lean) | [`81b00a04f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/81b00a04f6af730725d7e9b0f6e316648067cc2b) |
| 2026-12-13 | [L-erdos-e1191-window-difference-capacity](lean/Conjectures/Erdos/E1191WindowDifferenceCapacity.lean) | [`7a73f0618`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7a73f0618bdf78f32e46905ba48bcb62c9aa7259) |
| 2026-12-13 | [L-erdos-tuza-anchor-double-subdivision](lean/Conjectures/Erdos/TuzaAnchorDoubleSubdivision.lean) | [`011a510ae`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/011a510ae1c7ab35fe6c89a03b372756d9126352) |
| 2026-12-13 | [L-erdos-e1191-binary-lag-residue-upper-table](lean/Conjectures/Erdos/E1191BinaryLagResidueUpperTable.lean) | [`48c9176d9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/48c9176d9bf2a3ad73258fc442a1d0a3a253bfa4) |
| 2026-12-13 | [L-erdos-e66-joint-shift-survivor-count](lean/Conjectures/Erdos/E66JointShiftSurvivorCount.lean) | [`d6a36dfba`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d6a36dfbae275462224dcd0e130542ec3c2b9208) |
| 2026-12-13 | [L-erdos-e1191-three-window-lag-moment](lean/Conjectures/Erdos/E1191ThreeWindowLagMoment.lean) | [`e923c0c6f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e923c0c6f23d42d88dfce064ead08a44d3214618) |
| 2026-12-12 | [L-erdos-smooth-triples-weighted-prefix-contraction](lean/Conjectures/Erdos/SmoothTriplesWeightedPrefixContraction.lean) | [`1ccf98caa`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1ccf98caa8598c3d6113aac84a0fe033b26c7c67) |
| 2026-12-12 | [L-erdos-smooth-triples-periodic-binary-potential-bound](lean/Conjectures/Erdos/SmoothTriplesPeriodicBinaryPotentialBound.lean) | [`0998cf557`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0998cf55775f7af7b2023c9e04c172fb8bd94020) |
| 2026-12-12 | [L-erdos-e1191-separated-sidon-window-join](lean/Conjectures/Erdos/E1191SeparatedSidonWindowJoin.lean) | [`fcc0ad550`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fcc0ad5509822b5f2ebdd99a74b60716534191b5) |
| 2026-12-12 | [L-erdos-tuza-paired-block-cover](lean/Conjectures/Erdos/TuzaPairedBlockCover.lean) | [`dcba1d142`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/dcba1d142acc93ce9b96a63ca51801ed79ef647e) |
| 2026-12-12 | [L-erdos-e66-two-cell-prefix-transfer](lean/Conjectures/Erdos/E66TwoCellPrefixTransfer.lean) | [`868048d1f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/868048d1fcbe1cfcbabe0fdd1d90db376446b773) |
| 2026-12-12 | [L-erdos-tuza-triangle-clique-support](lean/Conjectures/Erdos/TuzaTriangleCliqueSupport.lean) | [`053238f4b`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/053238f4bb5415d2e5fa6c22b5852eac9fc563b5) |
| 2026-12-12 | [L-erdos-e1191-residue-join](lean/Conjectures/Erdos/E1191ResidueJoin.lean) | [`0eb4fb215`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0eb4fb215fc7de79797b3e0cb309221563705ab8) |
| 2026-12-12 | [L-erdos-e1191-prefix-thinning](lean/Conjectures/Erdos/E1191PrefixThinning.lean) | [`39d8bec81`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/39d8bec811eecfd148a6c6ea5c4672a6f766e5f1) |
| 2026-12-12 | [L-erdos-tuza-exposed-block-count](lean/Conjectures/Erdos/TuzaExposedBlockCount.lean) | [`2b7660f48`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/2b7660f48cdc6c4e6c78b14e733d3339ca9f5afa) |
| 2026-12-12 | [L-erdos-e1191-sidon-prefix-compactness](lean/Conjectures/Erdos/E1191SidonPrefixCompactness.lean) | [`52eb0c76f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/52eb0c76ff68aec4c0f83afb80362f06e2bef2ed) |

### Goldbach（10）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-13 | [L-goldbach-agf-waring-gaussian-five-octant-squares-parabolic-obstruction](lean/Conjectures/Goldbach/AgfWaringGaussianFiveOctantSquaresParabolicObstruction.lean) | [`c07dd0862`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c07dd0862f724c27b11ebe3826eefaf8d581887c) |
| 2026-12-09 | [L-goldbach-kc-deviation-near-point-grh](lean/Conjectures/Goldbach/KcDeviationNearPointGrh.lean) | [`3413fe018`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3413fe01836381717de664b3d7f829950268b7e4) |
| 2026-12-09 | [L-goldbach-kc-deviation-polynomial-values](lean/Conjectures/Goldbach/KcDeviationPolynomialValues.lean) | [`0935e698d`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0935e698dbf3f43132adbdb2ae7919116c65173f) |
| 2026-12-08 | [L-goldbach-kc-deviation-exception-fifth-log](lean/Conjectures/Goldbach/KcDeviationExceptionFifthLog.lean) | [`b3c5240ec`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b3c5240ecc0425dc8dd0425a0c5b57b1e7c2582d) |
| 2026-12-08 | [L-goldbach-mertens-gonek-hejhal-negative-moments-barrier](lean/Conjectures/Goldbach/MertensGonekHejhalNegativeMomentsBarrier.lean) | [`2f5a20cd0`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/2f5a20cd0406f6263757475f87ebaeaf3032591f) |
| 2026-12-08 | [L-goldbach-polylog-beukers-tang-hypergeometric-irrationality](lean/Conjectures/Goldbach/PolylogBeukersTangHypergeometricIrrationality.lean) | [`8de3c915c`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8de3c915c1ecf760cde6ea04611b616a7eaefe00) |
| 2026-12-08 | [L-goldbach-dualsmale-fullplane-lyapunov-high-centroid](lean/Conjectures/Goldbach/DualsmaleFullplaneLyapunovHighCentroid.lean) | [`cbc95df48`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cbc95df4862d807e9e4d8c3d7870a05a8441d992) |
| 2026-12-08 | [L-goldbach-dualsmale-maxmodulus-l2-rouche-and-scaling-law](lean/Conjectures/Goldbach/DualsmaleMaxmodulusL2RoucheAndScalingLaw.lean) | [`276f6e745`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/276f6e74588955d36e8f863ae5f878791755280c) |
| 2026-12-05 | [L-goldbach-chowla-hadic-fiber-equidistribution](lean/Conjectures/Goldbach/ChowlaHadicFiberEquidistribution.lean) | [`404f9826d`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/404f9826de403e358dcaba5d1b084231ae773ba1) |
| 2026-12-03 | [L-goldbach-red-team-a-circle-absolute-mass](lean/Conjectures/Goldbach/RedTeamACircleAbsoluteMass.lean) | [`220483e78`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/220483e788e97725fa9211c2ef5d2f2134a56480) |

### LonelyRunner（4）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-13 | [L-lonely-runner-primitive-speed-extension-by-ratios](lean/Conjectures/LonelyRunner/PrimitiveSpeedExtensionByRatios.lean) | [`63786d757`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/63786d7578e09237b3021e1280f2b11ec76dd548) |
| 2026-12-13 | [L-lonely-runner-shortest-congruence-square-and-phase-separation](lean/Conjectures/LonelyRunner/ShortestCongruenceSquareAndPhaseSeparation.lean) | [`baa0c27b0`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/baa0c27b0f7938320d4f88dad6707b0afea371ff) |
| 2026-12-12 | [L-lonely-runner-two-grids-common-parameter](lean/Conjectures/LonelyRunner/TwoGridsCommonParameter.lean) | [`e08df9ac0`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e08df9ac0375ae1c79c02bbba580e4103db0ed1f) |
| 2026-12-12 | [L-lonely-runner-four-anchor-low-branch-replay](lean/Conjectures/LonelyRunner/FourAnchorLowBranchReplay.lean) | [`66f749ac4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/66f749ac41a25f45880eb364600af07d73817e42) |

### OddPerfect（1）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-13 | [L-odd-perfect-red-b-one-outside-high-valuation](lean/Conjectures/OddPerfect/RedBOneOutsideHighValuation.lean) | [`6728359ec`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6728359ecf7bf157affb32b666dcc44ccb0b526a) |

### Tfc（4）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-12 | [L-tfc-strip-swap-deficit](lean/Conjectures/Tfc/StripSwapDeficit.lean) | [`0249e1cce`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0249e1cce7e895a78ec2b065bda3a97f73e40648) |
| 2026-12-12 | [L-tfc-strip-contact-inverse](lean/Conjectures/Tfc/StripContactInverse.lean) | [`145244cdc`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/145244cdcb06263d6c605acc036f8fe84a003c92) |
| 2026-12-12 | [L-tfc-strip-trace-residual](lean/Conjectures/Tfc/StripTraceResidual.lean) | [`0f872f1f6`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0f872f1f6296d8cebbf1bde2efc68fac7913d770) |
| 2026-12-12 | [L-tfc-strip-shell-interaction](lean/Conjectures/Tfc/StripShellInteraction.lean) | [`6acde2968`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6acde2968f4b905f4f285eb8f3c9f176fc4302c7) |

### TwinPrimes（3）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-14 | [L-twin-primes-odd-affine-asymmetric-square-tail](lean/Conjectures/TwinPrimes/OddAffineAsymmetricSquareTail.lean) | [`d618a27a2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d618a27a2c8bb7d64019ae87250f015f5a98435c) |
| 2026-12-14 | [L-twin-primes-near-products-sum-and-product](lean/Conjectures/TwinPrimes/NearProductsSumAndProduct.lean) | [`fb91a787b`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fb91a787beecbf3c3f0c060dd64e5e59c20e6c1d) |
| 2026-12-14 | [L-twin-primes-conductor-lifts-mobius-projection](lean/Conjectures/TwinPrimes/ConductorLiftsMobiusProjection.lean) | [`5972f356b`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5972f356b72091e33bef8aa0569749feb34c0497) |

### Vizing（10）

| 日期 | 任务 | 上游提交 |
| --- | --- | --- |
| 2026-12-13 | [L-vizing-cluster-rectangle-projection-bound](lean/Conjectures/Vizing/ClusterRectangleProjectionBound.lean) | [`c3ece93db`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c3ece93dbc01331b24f310ac42a7684c354c0204) |
| 2026-12-13 | [L-vizing-packing-remainder-block-counts](lean/Conjectures/Vizing/PackingRemainderBlockCounts.lean) | [`0157ca40b`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0157ca40b3cf18d321d862b20657b47b337e902d) |
| 2026-12-13 | [L-vizing-redundant-center-row-replacement](lean/Conjectures/Vizing/RedundantCenterRowReplacement.lean) | [`b1f3fe2f4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b1f3fe2f446423ef4cb5cce7628f4daf3636d88f) |
| 2026-12-13 | [L-vizing-packing-column-neighborhood-counts](lean/Conjectures/Vizing/PackingColumnNeighborhoodCounts.lean) | [`29a10e16f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/29a10e16f7d5aa945b6ec7ae8a7b33a2638bb6d3) |
| 2026-12-13 | [L-vizing-rational-box-relaxation-and-refinement](lean/Conjectures/Vizing/RationalBoxRelaxationAndRefinement.lean) | [`a593ba47e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a593ba47eb63a9ee996ddc329f168d2ae09e3f15) |
| 2026-12-13 | [L-vizing-prefix-extension-witnesses-for-critical-graphs](lean/Conjectures/Vizing/PrefixExtensionWitnessesForCriticalGraphs.lean) | [`ddd3d9c5a`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ddd3d9c5ae4458ecfabd8c69bc0a6e7e47ee65be) |
| 2026-12-13 | [L-vizing-closed-box-affine-certificate-soundness](lean/Conjectures/Vizing/ClosedBoxAffineCertificateSoundness.lean) | [`944a1695f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/944a1695f06e06d2559c680b89dd164b74ba2430) |
| 2026-12-13 | [L-vizing-trimming-into-limited-sets](lean/Conjectures/Vizing/TrimmingIntoLimitedSets.lean) | [`e73436199`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e7343619946d6f98cf64fcdc5f57321c8090f020) |
| 2026-12-13 | [L-vizing-one-edge-drop-and-packing-pair-completion](lean/Conjectures/Vizing/OneEdgeDropAndPackingPairCompletion.lean) | [`8d024a79f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8d024a79f5bbcabe459f0463ff22ad338f3205a4) |
| 2026-12-13 | [L-vizing-finite-role-checks-for-four-labels](lean/Conjectures/Vizing/FiniteRoleChecksForFourLabels.lean) | [`97642030d`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/97642030dd302ca375fdb587c550c867d95f7885) |
