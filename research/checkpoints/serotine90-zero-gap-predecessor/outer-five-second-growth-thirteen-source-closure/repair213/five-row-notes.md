# FiveRow original213 source repair

Status: complete source packet; native pending.

## Observed failure

The saved original log b72778aec88350f96e7c912985275b6f477ce55c belongs to run 51904249085 / job 160474582630 at source c2d5f8ca8374eb025298a518dc49a11cbd6a3384. It reports FiveRowCertificates exit 134 with `Stack overflow detected. Aborting.`. It supplies no declaration location. The log was read only from the already saved immutable Git blob; no original provider request occurred.

## Exact repair

Baseline ae81e8518039254d34bc42ca0143619cb79798d7 becomes a1e3f417cfde612cce04f7634c3698af9a5e6f7c (5762498 UTF-8 bytes).

1. Replace every one of the 11,824 `allStates_node_intro _ _ _ _` applications by its exact predicate, original pivot, original left subtree, and original right subtree. The source parser matches all 3,969 containing proofs, every existing pivot cell proof, 3,958 named child references, and 11,835 empty-child proofs. No target table or cell predicate is evaluated.
2. Append one `rfl` after `rw [hp, hl, hr]` in the ordinary Boolean introduction theorem. This is recorded separately from the stack hypothesis.
3. Add 14 ordinary `#check` milestones: the introduction theorem, the final tree definition, and the 12 existing certificate stages. Their exact names appear in the API.

The original local proof-term depth is 5; the maximum inline tree-expression depth is 4. The trees are already split and balanced. The proposed mitigation targets elaborator argument inference, not another tree rebalance. No localized cause, successful compilation, resource-fit, or performance assertion is made.

## Preserved mathematical interface

The closed public `five_row_residual_finite_certificate` has zero explicit arguments and all 12 original conjuncts. Full type 4888af4ade9e88e25530228181d0a5137dbe5cf7 and imported audit 578fa9114b94d5138772d69e517f255b5eddff7b remain exact. All 28 public declaration interfaces remain unchanged; 27 public declaration bodies are byte-exact, with only the Boolean helper body receiving rfl. No new declarations are introduced.

All 2,958 StateTree definitions, the complete 19-column splitter, the fixed-cell predicate, all 11,824 finite cell proof bodies, the initial membership proof, and the final certificate proof remain exact. The sole Geometry import remains bound to ea4012b96675e27403b6cdb61553cc9f2f7bcc42. This packet does not promote that dependency or any failed-module output.

Options remain autoImplicit false, Elab.async false, maxRecDepth 100000, and maxHeartbeats 64000000. No native command, census, controller change, provider acquisition, or ref action was performed.

## Reproduction and inverse

The verifier 2a143b5dbfdb0f9708dc6fd0673035c0d7beae66 is a JavaScript expression returning `verifyFiveRowRepair`. Fetch the exact immutable text inputs listed in 68584f9b50fbbf69d1ab6a085bef41c95d37f802 and call that function. It performs only source parsing, Git byte identities, exact positional forward/inverse reconstruction, and API correspondence.

The complete inverse 937d0da3ef509079fff9e1291f580032186cdcbd separates three source stages (11,824 argument edits, one rfl edit, 14 marker insertions) and one API metadata stage. All offsets are ECMAScript UTF-16 code units, while Git identities use the complete UTF-8 bytes. Mechanical record 61899e9722f07d8b265d371ed1f08cbb3b57b767 retains every original node binding and named child binding. The 43 checks pass. Finite candidate checks executed: zero.

All written packet blobs are below 8 MiB and were fetched back exactly after creation. Independent peer and native review remain separate gates.
