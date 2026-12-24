# Actual196 sixth support 和 actual carry ports

Status: SOURCE_ONLY. This checkpoint contains two complete Lean proof drafts 和 two expanded imported-audit examples. Native build, fresh kernel replay 和 axiom-audit execution have not been performed for this module. No pending dependency is treated as accepted.

## Exact scope

Write U = columnSum d L for the canonical word at orbit 196 t. Both endpoints retain t ≥ 1, the original canonical representation, width L ≥ 3, all seven literal carry decisions 0001000, Q 0 = 11, Q 1 = 2, 和 Palindrome (orbit 196 (t + 7)).

- actual196_0001000_ten_nine_sixth assumes U 3 = 10 和 U 4 = 9. It concludes 11 ≤ L, U 5 ∈ [8,9], carry U 5 = 1, 和 carry U (L - 5) = 0.
- actual196_0001000_eleven_four_sixth assumes U 3 = 11 和 U 4 = 4. It concludes 11 ≤ L, U 5 ∈ [5,6,7], carry U 5 = 0, 和 carry U (L - 5) = 0.

These are conditional restrictions on the same actual history. Neither endpoint excludes its entire branch or resolves P196.

## Actual predecessor 和 clock binding

The private actual_two_context applies the original integrated zero/two/nine theorem at the original t,d,L. The supplied Q 1 = 2 selects its second arm, providing L ≥ 4 和 U 0, U 1, U 2 = 1,7,15. No independent inverse word is introduced.

The predecessor is exactly orbit 196 (t - 1). The original t ≥ 1 gives t - 1 + 1 = t. The existing orbit_add theorem proves step (orbit 196 (t - 1)) = orbit 196 t. canonical_exists supplies only a canonical representation p,W of that genuine positive predecessor. The target remains the original d,L. The palindrome at t + 7 is transported to eight literal steps after this same predecessor. This clock-binding block is the already accepted integrated029 pattern.

All physical support, port, width 和 incoming calls receive the same predecessor, canonical source, canonical target, original carries 和 transported eight-step palindrome. Incoming's canonical inequality requires no palindrome premise; its source 和 target are nevertheless identical to the physical calls.

## Incoming Sixth4 API 和 the exact lower bound

The original peer91 endpoint is

P196.Direct196Nongrowth.OuterOne1715NeighborSixth.canonical_prefix_1715_neighbor_sixth_bounds

with arguments n,d,e,W,N,w,v, canonical n/d/W, canonical (step n)/e/N, 4 ≤ N, target column prefix (1,7,15,w,v), 10 ≤ w, w ≤ 14, w ≤ v + 8, 和 v < w. Its conclusion is

8 ≤ N ∧ v + 8 ≤ w + columnSum e N 5 ∧ w + columnSum e N 5 ≤ v + 19.

For w=10,v=9, this gives 7 ≤ U 5. Intersecting that bound with the physical support [0,1,2,3,4,6,8,9] yields exactly [8,9]; the physical support excludes 7. The incoming theorem alone does not claim 8 ≤ U 5.

The eleven/four branch reuses its existing physical support 和 both actual ports directly. Repeating the incoming theorem there would only give the weaker lower bound 1 ≤ U 5, so no such redundant call appears.

## Immutable dependency sources

1. Integrated actual196 residual: original source commit 34a3ddec72410ab01f59a0d3b7ea5edc877acd58, research/checkpoints/serotine92-outer11-actual196-residual/integrated029/OuterElevenActual196Residual.lean.txt. Original native receipt 6b3e77826252ea2b23e487a397769c4bd9d2acec; metadata-only completion f23ffc6cd8bcc251c010137516be8d7efbb8cdd1, run 51684746070. Source SHA256 93bfb45094daaa465190f2cb87feaa0be6950e0de4f631fb6271968134ff0683. Its native proof 和 completion are accepted; no old proof work was repeated.
2. ElevenFour 和 TenNine physical support/ports: final source commit 18aab388ae2d8583ea006f475ada3dc98f320a42. Paths research/checkpoints/serotine92-neighbor-sixth/OuterElevenElevenFourSixth.lean.txt 和 research/checkpoints/serotine92-ten-nine-sixth/OuterElevenTenNineSixth.lean.txt. SHA256 192250d40c70881579355acff405595c9ee4b530aa44f69611f6e542ab365e5c 和 6a3ce8ae6a97f6d5c125da015ab50eea8dafcc701e2b85a559b0dd85b5e27d16. Native acceptance pending at checkpoint creation.
3. Width2: original cfc2b1c7456cb5c376312714d851aa29a0ed1190, research/checkpoints/serotine92-neighbor-sixth-width/OuterElevenNeighborSixthWidth.lean.txt; source SHA256 e78d7f6412291e59ca00f77fb335aec8716e9af2d3276e391e00a133be0d4442. Independent source review d86f148bba8674553490b1729b8d386c6fd33216. Native acceptance pending.
4. Incoming Sixth4: original 21510dece827a3f301e61227b5baac608de3a341, research/checkpoints/serotine91-1715-neighbor-sixth-20261224/sources/OuterOne1715NeighborSixth.lean.txt. Source blob 97b90a1efa3337d9d5505f1a2df459a1e9270d6d, 7837 bytes, SHA256 f071b8b89f1b281f34de4c8eee86c87423b36ba9db8b5be1008fc3692db2a04e. Original expanded audit audit/ImportedAudit.lean.txt, blob 6a99526670945bb3274891a3d02435000d33045b, 2927 bytes, SHA256 ced58321381dba9cb33f59af2b3d63fd02a7680178456aa765861efdf7ee916c. Both exact original files were read. Native acceptance remains pending.

## Audit 和 preservation

ImportedAudit.lean.txt contains each complete public type, including the original actual clock, canonical word, all carries, final palindrome, branch hypotheses 和 all three support/port conclusions. Each example applies the endpoint to every argument explicitly. Two #print axioms queries are included. No unused proof names are placed inside an explicit forall.

Static checks matched both audit types to the public source headers, retained the original full premise block, checked the literal eight-step palindrome type, balanced delimiters, 和 found no forbidden proof placeholders. These checks are source checks, not Lean acceptance.

Only this excluded checkpoint is added. No original module, scalar, incoming enumeration, registry, active Lean tree, workflow or branch is modified. No native gate is activated. Genuine acceptance of pending imports is required before the separate owner-controlled finite verification route can run.
