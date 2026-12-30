# K-four unit-four carry and exit lemmas

This isolated Lean 4.19.0 project preserves fourteen original source identities (421,131 original bytes), with one ten-byte import adaptation in the current sources, twelve exact imported-type audit drivers, and their selected historical evidence. It covers the K-four positive second, continuation, reset, quartet, small-exit and unit-four coupling interfaces, together with OuterStepImage and reverse-departure interfaces.

**Current status:** source and provenance preservation. The reproducible entrypoint is prepared but unrun. A fresh clean build and official default replay of all fourteen modules, followed by the twelve imported audits, remain pending. Historical results are not this project's runtime result. This project is not added to active `lean/`, the registry, workflows or the frozen 7,492-module native closure.

## Exact source and audit layout

Every public declaration and proof body remains unchanged. The Bridge uses the mathematical Prefix739 module path and OuterStepImage changes only its import of that module. The twelve other source/module pairs remain literal. The order below is a dependency order.

| Module under `P196.` | Historical coverage | Imported audit |
| --- | --- | --- |
| `Foundations.LychrelDigitSums` | A6 exact source/object/kernel-key acceptance | No separate full imported-audit driver established |
| `Direct196Nongrowth.KFourPositiveSecondCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourPositiveSecondCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourPositiveContinuationCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourPositiveContinuationCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourUnitFourPositiveInteriorCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourUnitFourPositiveInteriorCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourPositiveResetCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourPositiveResetCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourPositiveQuartetCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourPositiveQuartetCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourPositiveExitResetCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourPositiveExitResetCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourPositiveSmallExitCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourPositiveSmallExitCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourUnitFourExitSixCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourUnitFourExitSixCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourUnitFourCoupledExitCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourUnitFourCoupledExitCore/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourUnitFourSmallCouplingCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourUnitFourSmallCouplingCore/ImportedAudit.lean) |
| `Prefixes.Decimal196.Prefix739.PalindromeBridge` | A6 exact source/object/kernel-key acceptance | No separate full imported-audit driver established |
| `Direct196Nongrowth.KFourOuterStepImage` | Scoped compile, default replay and imported audit | [Driver](audits/KFourOuterStepImage/ImportedAudit.lean) |
| `Direct196Nongrowth.KFourUnitFourReverseDepartureCore` | Scoped compile, default replay and imported audit | [Driver](audits/KFourUnitFourReverseDepartureCore/ImportedAudit.lean) |

The [literal Bridge source](P196/Prefixes/Decimal196/Prefix739/PalindromeBridge.lean) now uses the mathematical Prefix739 module path. OuterStepImage changes only that import. No executable Agent104 alias is included. The [complete one-import inverse](evidence/OUTER-IMPORT-CORRESPONDENCE.json) preserves the original OuterStepImage body and identity. Historical A6 and Outer admissions remain bound to their original module/source identities; the changed Bridge module identity and changed Outer source require fresh verification. The Foundation is the exact historical 218,799-byte input, not a substituted later canonical version. Stale `SOURCE_ONLY_UNCOMPILED` comments remain literal. The [coverage assessment](evidence/HISTORICAL-COVERAGE.json) records later scoped historical admissions without editing those original bytes.

## Mathematical boundary

The checkpoint targets keep all hypotheses: SmallCoupling has eleven recorded public lemmas, nineteen full imported applications and 176 explicit arguments; OuterStepImage has two recorded public lemmas and two full applications with sixteen explicit arguments and no claimed novelty; ReverseDeparture has five recorded public lemmas and eight full applications with 85 explicit arguments, retaining its required `hnext` premise.

No actual-196 realization, original-29 completion or all-time palindrome-avoidance conclusion follows from packaging or compiling these statements. The assessment leaves original-29 unbound and P196 undecided. See the [authoritative obligation table](../../../../docs/OPEN_PROBLEMS.md#authoritative-obligation-table).

## Reproduction command

[verify.py](verify.py) uses only the Python standard library and supplied native binaries. It performs no download or network request. [lean-toolchain](lean-toolchain) fixes Lean 4.19.0; [lakefile.toml](lakefile.toml) describes this isolated library.

Provide the Lean and official default `lean4checker` executables whose whole identities match [SOURCE-MANIFEST.json](SOURCE-MANIFEST.json). The script derives the toolchain root from `<toolchain>/bin/lean`, verifies the pinned shared library, and records the selected standard-library inventory before and after. A version string alone is not approval of a restored runtime. The output directory must not exist and must be outside the project and toolchain.

```sh
python3 -I -B verify.py \
  --lean /absolute/lean4/bin/lean \
  --checker /absolute/checker/lean4checker \
  --output /absolute/new-k-four-unit-four-verification
```

The fixed sequence authenticates all selected bodies and rejects inherited project objects or unexpected Lean sources; compiles the fourteen current modules in dependency order with `-j1 -DautoImplicit=false -DwarningAsError=true -DElab.async=false`; runs the default official checker on all fourteen current module names; and compiles all twelve literal imported audits against those fresh objects. The import search path contains only the new object directory and selected toolchain library. Source and runtime inventories are checked again after execution.

Each native file operation has 8 GiB address space, 64 MiB stack, 1,200 seconds wall time and 1,200/1,201 seconds soft/hard CPU, followed by at most ten seconds for TERM and five for forced reap. Stdout and stderr are separately bounded at 4 MiB; overflow is failure, never a complete-stream claim. Object files are bounded at 1 GiB each and 2 GiB total. The successful sequence has forty file operations plus one compiler-version query. These source-declared bounds are not an execution grant.

The output preserves separate streams, true exits, timeouts, cleanup, exact commands, object identities and before/after snapshots. Any failure, overflow, unexpected axiom or incomplete cleanup produces a nonzero exit. A timeout remains unresolved. A successful future isolated-project receipt is distinct from active canonical verification or a mathematical conclusion.

**No execution of this entrypoint, build, official replay or audit is claimed by this migration.** No additional imported-type driver is fabricated for the two A6 support modules: fresh compilation and default replay of both remain required, while the preserved imported-audit domain is exactly twelve.

## Original identities and evidence

[ORIGINAL-PATHS.json](ORIGINAL-PATHS.json) maps every source and audit and all fifteen selected checkpoint source/audit/decision identities. Thirteen selected identities have sixteen authenticated repository aliases at `1e1d05bc35b5827abe40bb4c1e04b8230c880ba2`. The two standalone reverse-departure decisions have no invented repository path. The eleven support-module origins are native filesystem/Git custody, not authenticated checkpoint paths. [Complete original repository proof](evidence/ORIGINAL-REPOSITORY-PROOFS.json) retains the exact commit and seven raw directory responses.

Historical inputs are preserved in [A6 acceptance](evidence/A6-ACCEPTANCE.json), [fourteen-source context](evidence/NATIVE-SOURCE-CONTEXT.json), [paused coverage assessment](evidence/HISTORICAL-COVERAGE.json), [original checkpoint proposal](evidence/CP217-ORIGINAL-PROPOSAL.json), and per-module admission, actual and independent-review files under `evidence/`. The old proposal's `.lean.txt` destinations are superseded by real `.lean` project paths. Its unread companion-product locators remain historical locators; no complete binary-product acquisition is claimed. CoupledExit's literal audit was recovered from its complete ordinary-Git actual capsule; that capsule's compressed nested plan was not decoded for this placement.

No source statement, public declaration, proof body, audit application or original decision body is rewritten. The sole source-text change is the complete OuterStepImage import replacement recorded above.
