## Second observed failure 和 exact kernel proof successor

The first repair at `29879045c2c42b20b4408d5a9bc2dd8f5597dd77`, run51586028021/job159439523166, failed in the final `fifth_values` omega proof. Exact failed receipt SHA256 `5f590f7260d05801347db07171fe2f73c4a9731b659294f96e2db48ea5894ae8` 和 all changed sources are preserved in [1256666d](https://github.com/taco-jpg/p196-algorithm/tree/1256666d68aee0ceb3c2124e572d61bc1ed78cb2/research/checkpoints/ffba-left-tail-verified52/failed-arithmetic4-298790). The other three targets compiled; the batch did not reach official kernel replay. No target acceptance is inferred from cached Lake build labels.

Only the final proof of `OpeningElevenFifthArithmetic.fifth_values` changes. All four public headers 和 the first three proofs are byte-identical. The same bounded implication is checked by `decide +kernel` over Fin19, Fin19 和 Fin2, then instantiated with the original Nat hypotheses. Source SHA256 `26bcdd0cdab5bb5fb45ea82c8da397f73435392cbab6567f0b65b3b6aec70c16`. Registry, other target sources, verification implementation 和 resource limits remain unchanged. [Complete source8033350576](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8033350576). Actual acceptance is pending.

## Exact repair after the observed compile failure

The original source3f0a6dc8, full failed receipt7e402c27, and diagnostics are preserved in [e899e6c3](https://github.com/taco-jpg/p196-algorithm/tree/e899e6c3f7e6c68f43b2ae0c9be3048c0533fc82/research/checkpoints/ffba-left-tail-verified52/failed-arithmetic4-3f0a). No official replay occurred; RootFifteenBackwardArithmetic compiled only and is still pending.

The three source successors preserve every public theorem header. Common uses typed Nat equality composition in two places; Eleven normalizes constant division and remainder before omega in its final proof; RootEight explicitly changes the Fin-projection premise to v+b<10 before omega. Certificates, statements, dependencies, registry, verifier and limits remain unchanged. New target acceptance remains pending.

# Further LEFT-tail arithmetic: isolated verification checkpoint

Status: prepared sources, independent static reviews complete, hosted proof gate pending. The owner of execution and publication is root. This packet makes no current-main integration claim.

## Exact scope

Four unchanged modules each import only `Init`. The nine registered endpoints are conditional numeric implications; physical consumers must separately supply the actual shared-row equations and carry bounds. No returning cap, new trajectory, cap census, or P196 conclusion is asserted.

Pinned repository base: `c326b93216cd8674fe71f18b1da9e65af77b9a14`. Branch: `research/ffba-further-tail-arithmetic-20261224`. No accepted P196 source dependency is rebuilt or replayed as a target.

| Module | SHA256 | Endpoints |
|---|---|---|
| P196.UniformCapLeftTailDynamics.OpeningCommonSixthArithmetic | 1f836156e6153e97b458113d84e6d538ded62951830c73ad13612c07355a774f | 2 |
| P196.UniformCapLeftTailDynamics.OpeningElevenFifthArithmetic | c2f10b248cdc584b49c5b239dc356ef5e374b13db152621cc8f1eb84a0ad7986 | 4 |
| P196.UniformCapLeftTailDynamics.RootEightOpeningArithmetic | 924eae07e48bc83df55e0336b4821c934a9a2cae4dc2301f113beb5202e7894a | 2 |
| P196.UniformCapLeftTailDynamics.RootFifteenBackwardArithmetic | 6b6c89decfdb9aa148776720b5169a664b66d0ed6289679129b0164e816c2beb | 1 |

## Existing source reviews

- Root-eight opening arithmetic: review `5470481c7f5609993a0644146522dbf4c674c42beaae215a6a44832178755631`; complete source https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028020733 .
- Root-fifteen backward arithmetic: review `d50332629583b553c6cdea6cc1778baec282bbf2e5c5f4327674c365aeae249f`; source https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8030641501 and review https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8029917758 .
- Third-eleven fifth arithmetic: review `21da1f62c49804a29801bc9931142509646b608225d949f1d9739263c43cd022`; source https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8031510384 .
- Common-sixth arithmetic: review `c985fdd424027f5f7653850d40e6e1fc27194fc8af27b5c63377f5e2c3ee094c`; source https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8031510384 and review https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8031240936 .

The root-eight leaf proves the displayed nine-pair and fourteen-value scalar images under its explicit equations. The common-sixth leaf proves two scalar preimages. Its four finite checks range over Fin13/Fin19 and Fin2 exactly as stated in source. Root-fifteen and third-eleven leaves retain their original bounded arithmetic proofs. These compiler obligations have not been executed by this preparation.

## Gate and evidence

The existing `tools/verify.py --changed c326b93216cd8674fe71f18b1da9e65af77b9a14` runs unchanged with pinned Lean4.19, one thread, one replay job,8GiB and the20-minute gate-step limit. The source guard permits exactly these four files, their one new registry fragment, this report and the one branch workflow. It verifies exact source/registry hashes and Init-only imports.

Repository maintenance tests, catalog regeneration/check, reference checks, checkpoint checks and preservation checks remain enabled. Complete official receipt JSON, full verifier log, exact sources, registry, objects and source-bound four-target closure export are retained. Object existence is never acceptance. Any valid source-bound acceptance reuse remains distinguished in the canonical receipt; no forced repetition of an already accepted target is required.

No verifier, axiom, toolchain, Lake, foundation source, main branch or existing registry is changed. No script here bypasses the kernel. Acceptance requires the actual canonical receipt and exact source/object identities; this report's prepared status is historical until a separate complete receipt is published.
