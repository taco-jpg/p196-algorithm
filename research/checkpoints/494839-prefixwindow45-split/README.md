# PrefixWindow45 statement-preserving split candidate

Status: SOURCE-ONLY DESIGN; no Lean build, official replay, or resource-compliance measurement.

This package mechanically relocates the already accepted certificate from Git blob `c784949c725b1b9cf1ed47479e3fc56bda45e789`, SHA256 `3c80d653b7de6391fc85e395b9c56c25c4807584fb584276161e798a77097d12`. It introduces no new mathematical result, search, finite-domain enumeration, or predicate simplification. Every candidate is saved as `.lean.txt` outside the active Lean tree. Active21 和 prepared29 gate inputs remain untouched.

## Exact preservation contract

The public module remains `P196.W20ScalarT240.PrefixWindow45`. Its ten public theorem names, statements, proof bodies, 和 original `#print axioms` commands are copied exactly: `backward45` through `backward52`, `terminal53`, 和 `initial_triple`. The two private physical-edge projection helpers remain in that facade. The four smaller phase49..52 checks 和 the terminal/triple checks also retain their original proof text there.

The eleven data definitions retain the namespace `W20ScalarT240.PrefixWindow45`, names, literal order, 和 complete bodies: `domain45` through `domain53`, `triples45`, 和 `observedNext`. In particular, the original broad phase53 domain still contains all nineteen bounded second coefficients. The separate conditional Terminal53 profile has no role in this refactor.

All95 private `checked*_a00` through `checked*_a18` declarations are copied verbatim. The sole theorem-visibility change removes `private` from the five pre-existing aggregate declarations. Their complete `Fin.cases` proof bodies remain unchanged. Each aggregate stays beside all nineteen of its own private leaves, so no leaf theorem needs to become public.

## Candidate module map

All new modules are flat siblings. None is a child module of `P196.W20ScalarT240.PrefixWindow45`; this avoids the replay checker's module-name-prefix selection treating the support files as part of the original facade.

| Candidate module suffix | Existing declarations relocated | Finite work already present |
|---|---|---|
| `PrefixWindow45Data` | Eleven unchanged definitions | No finite proof |
| `PrefixWindow45Phase45Head4` | `checked45_4_a00`..`a18`, `checked45_4` | 19 existing leaves |
| `PrefixWindow45Phase45Head9` | `checked45_9_a00`..`a18`, `checked45_9` | 19 existing leaves |
| `PrefixWindow45Phase46` | `checked46_9_a00`..`a18`, `checked46_9` | 19 existing leaves |
| `PrefixWindow45Phase47` | `checked47_13_a00`..`a18`, `checked47_13` | 19 existing leaves |
| `PrefixWindow45Phase48` | `checked48_7_a00`..`a18`, `checked48_7` | 19 existing leaves |
| `PrefixWindow45` | Original public API, edge helpers, six smaller finite checks | Original tail copied exactly |

Each heavy file imports only Data. The facade imports the five heavy files. Data imports the original `ExceptionalPrefix` dependency. Namespace, `autoImplicit`, `Elab.async`, heartbeat, 和 recursion options are unchanged in every proof file.

The five exported aggregate contracts are precisely the old universally quantified checks: `a,b,d : Fin 19`, `c : Fin 2`, the same actual `partialEdgeB` at the fixed phase/head, membership of the same `observedNext` in the next domain, 和 membership of the source in the current domain. There is no new inlet, target, boundedness, or periodicity premise. `MANIFEST.json` includes the full five Lean statements 和 proof-body fingerprints.

## Resource scope

Each heavy file contains19 pre-existing bounded leaf checks. Each leaf quantifies19*19*2 =722 coefficient/carry tuples, so each heavy family retains13,718 tuples. The facade retains four722-tuple checks, the19-value terminal check, 和 the106-entry projection of the existing phase45 domain. These are counts of the original source bounds, not new evaluations or runtime estimates. The total remains101 `decide +kernel` proof blocks.

The candidate does not claim the8GB/20-minute budget is met. Fresh measured compilation 和 official target-module replay remain necessary for resource acceptance. Imported object loading also consumes resources. The design reduces the original monolithic target into five independently checkable heavy families without changing any finite proposition. A further split would only be justified by a measured oversized family; this package does not pre-emptively create95 public leaf contracts.

At main `120654292790a5aa424a0a1052594cfe6ac83430`, AGENTS blob `526b15c0b51a0ef963b277b31cdbce192c4a4da1` specifies8GB 和20 minutes per active Lean file 和 directs oversized certificates to be split while preserving exact statements. It supplies no compilation-only or kernel-replay exception. MAINTENANCE blob `f583dceef15f3d662f68b60c3c449a99e3ad8d44` distinguishes build/replay/axiom gates but supplies no different resource rule. Summed versus per-stage time accounting is not specified. Historical archive separation does not expressly exempt active source because it was accepted earlier.

## Integration boundary

The existing facade path 和 ten public contracts survive. Official verification must select all six added support modules; the five aggregate contracts can receive explicit support audits without being presented as new research results. With those five audits, composing this refactor with the otherwise unchanged29/11/96 proposal would produce35 modules /11 groups /101 endpoints. This is an impact calculation, not an activated gate configuration.

Original accepted receipts remain preserved. Relocated declarations change module source identities 和 compiled objects, so the existing21-module artifact must not be relabeled as accepting this split. Downstream import-closure checks 和 source-bound gate pins require a separately reviewed update after the timing/policy audit. No active source, registry, verifier, workflow, replay ledger, or branch was edited.

## Source mapping receipt

`check_mapping.py` checks only text relocation, hashes, declaration counts, literal-list lengths, 和 exact preservation of all leaf/public proof text. It does not execute a finite predicate or invoke Lean. Running `python3 check_mapping.py` writes `MANIFEST.json` 和 reports the static correspondence. The candidate files already contain the complete actual Lean source; no mathematical argument must be reconstructed from this document.
