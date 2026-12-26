# Gate196 manifest order repair

## Exact failure and scope

Root's original run51886393773 / job160417464792 / attempt1 failed at the initial workflow equality assertion. Root's saved original log is6752dd515ca83100920734161f662899d5f44937; this review did not read that log or contact the provider. The root-reported failure occurred before any donor download or native action.

The immutable failing head is4fc63d07dde12942630285e422e919cdc7888277. Its bound manifest9fe491e27f7a064ea4a8a8db827f0f15ec3e0706 is exactly the original NULL manifest2bdd5bd896aa9b5ae284da9264cbfbb901d95af7 with base_commit set to5be54324a3f2cb0be6df0790132a5aa46b14a771. That was independently compared as complete JSON.

## Defect

There are37 actual top-level expected_manifest fields. Complete reconstruction from wrapperc996, constantsde8, legacy authoritya4ba, admission41ab, and original actual1359 authorityd42 matches35 original fields. Only retained_not_imported_modules and provenance_only_modules differ. All donor metadata, source/type/audit records, accepted keys, ownership_files order, resource limits, helper identities, and support maps already match.

The source constructs retained modules from the ordered APPLICATION_ACCEPTED_MODULES list. The original manifest construction instead used the accepted_dependencies dictionary's insertion order. Those orders agree on the first30 legacy entries but differ for four central-one modules. The source order is:

1. ZeroGapNineFifteenOtherCentralOneSuffixCertificates
2. ZeroGapNineFifteenGrowingCentralOne
3. ZeroGapNineFifteenUniformAncestryCentralOne
4. ZeroGapActualNineFifteenUniformAncestryCentralOne

The incorrect manifest order was ActualCentralOne, GrowingCentralOne, OtherSuffixCertificates, UniformCentralOne. Python dictionary equality disregards dictionary insertion order; Python list equality still requires the correct position. The wrong retained order then propagated through the first-occurrence provenance construction.

The earlier author40 record is retained as historical evidence. Its check22 used Object.keys(m.accepted_dependencies) for retained order and check40 propagated that result. Those checks did not establish runtime expected_manifest equality. The new verifier derives all fields directly from the exact source literals and ordinary construction expressions, without executing any controller.

## Minimal repair

Selected NULL manifest: ea12b3df0f703e347ab0d01fddb9c44fc9d0f5e9.

Exactly two full field spans are permuted. Both lists retain every member and their lengths37 and47. Only three positions differ in each four-module block because GrowingCentralOne already occupied the correct second position. Both entire forward and reverse transformations reproduce the exact files, each75,714 UTF-8 bytes.

The corrected manifest matches all37 reconstructed fields with base_commit=null. Root can later bind the clean base through the usual separate exact edit. No bound retry manifest, workflow, or ref is created here.

Wrapperc9969e3912da3272b55074d08092ae4bfa7b3d76, constantsde8cac7d236360ac588ed4a433735ccb1f21ad20, registry8dd224d6eab62fc74361dcc2594d22eec9fd5a74, every source, every imported audit, and the equality assertion remain unchanged.

## Preserved scope

Three fresh modules / three FIRST replays / three full zero-argument audits; output field counts3/136/136. Actual old importFoundation1; retained original38 modules /266 products /267 files /23 owners;37 retained modules are not imported. The same genuine6535 ledger and both complete original archives remain selected. Fresh21 products give287 final products. All resource limits and original receipts remain exact.

## Verification

The published pure-JavaScript verifier parses only immutable source text and JSON. All eight source/input Git identities pass, all37 fields are compared, both ordered-list memberships are unchanged, both whole-file inverses pass, and35 explicit checks succeed. This is source verification only. Controller executions, new native actions, provider log reads, binary acquisitions, and ref changes by this agent are all zero.
