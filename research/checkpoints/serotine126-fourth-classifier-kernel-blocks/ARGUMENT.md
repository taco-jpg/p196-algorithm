# Fourth-column classifier: bounded kernel-block proof alternative

Status: complete excluded Lean source. Independent source review and all native stages are pending. This is a proof-organization replacement of an unaccepted theorem; no new mathematical conclusion, hypothesis, program, or public interface is introduced. P196 remains unresolved.

## Exact retained mathematical statement

The original public endpoint candidate_support takes x : Fin19, code : Fin512, u : Nat, and the SAME original program equality candidate x.val code.val = some u. It concludes x in {2,4,6,8,9} and u in {4,5,6,7,9}. The 213-byte full binder/conclusion block, 639-byte expanded audit, Quad, cut, step, withPrefix, candidate, both imports, all options, final axiom query and namespace end are unchanged byte-for-byte.

The original candidate performs nine linked Option transitions with clock010100100, validates each prescribed first-seven triple, checks all four terminal coordinates, and returns row6.d. The proof still consumes precisely this candidate. It does not introduce independent rows, a table-membership hypothesis, a weakened terminal check, or an output bound on u.

## Proof structure

1. resultSupported x code examines the actual original candidate result. For none it is true; for some u it is decide of the exact public conjunction of disjunctions.
2. checkBlock x base n is the Boolean conjunction of resultSupported x(base+i), for i<n. A small induction checkBlock_sound proves this implication for every member. Its successor case decomposes the actual Boolean conjunction and uses i=n or i<n; the latter follows from i<n+1. This induction does not unfold candidate.
3. There are608 independent private opaque theorem declarations:19 initial coefficients times32 blocks. Each theorem checks exactly16 consecutive codes by decide +kernel. No external computation supplies their truth, and no output table is imported. If any existing candidate violates the claimed support, its block cannot be proved by kernel reduction.
4. For each fixed x,32 Fin.cases applications assemble the corresponding opaque block theorems. Nineteen further Fin.cases applications assemble all x : Fin19. Empty Fin0 branches use the standard Fin.elim0; these are genuine impossible indices, not arithmetic assumptions.
5. For a supplied code : Fin512, code_split proves q=code/16 is below32, r=code%16 is below16, and16q+r=code. The actual block certificate and checkBlock_sound give resultSupported at exactly code.val.
6. The public proof unfolds only resultSupported, rewrites by the supplied candidate equality, and applies of_decide_eq_true. Its conclusion is the original full support statement.

The19*32*16=9728 addresses are the original finite domain. GENERATE.js writes theorem declarations and Fin.cases syntax; it never evaluates candidate, an orbit, a carry, or a saved input/output record. Static index checks verify partition completeness only. Mathematical verification remains inside Lean.

## Why this is a substantive proof-organization change

The replaced private section contained symbolic row extraction, arithmetic helpers and nine continuation proofs. Its successful source/API review did not establish native acceptance. The latest actual attempt terminated before any object or compiler diagnostic appeared. No declaration-level bottleneck has been measured, so this packet does not attribute the timeout to a particular helper.

This alternative removes that entire unaccepted symbolic proof chain. It also avoids the older single quantified Fin19-by-Fin512 decidable proposition: every closed kernel obligation is now a separate16-input Boolean block, and the final composition references opaque proofs. Small block size limits each individual closed reduction; it is not a claim that aggregate runtime is known. The existing maxHeartbeats16000000/maxRecDepth100000 and root1CPU/8GiB/1200-second aggregate native contract remain unchanged. No native process ran during authoring.

The accepted SixRecurrenceSupport import is retained byte-for-byte for dependency-context stability. Its theorem body is not repeated, replayed, or recompiled here. The new finite proof does not need to extract six scalar recurrences to consume that theorem; that alternative organization was precisely the still-unaccepted chain being replaced.

## Exact source reconstruction and verification limits

SOURCE_DELTA.json carries both literal replacement blocks and complete inverse references against actual failed source749a5d2a. Full forward and inverse reconstruction were executed and match both UTF-8 source hashes. The only edits are the private proof section and the public proof body. The audit is the original blob67fc343c43cbe7a074062fa330e27af5f0d950eb.

The actual Lean4.19 Fin.cases/Fin.elim0, Bool.and_eq_true and of_decide_eq_true APIs were read from official leanprover/lean4 sources. Bool.and_eq_true is an equality of propositions, and the new proof uses rw, not an assumed Iff API. Existing Nat.mod_lt/Nat.mod_add_div supply the exact arithmetic partition. No custom axioms, sorry, admit, unsafe evaluator, native_decide, external result table, or noncomputational assumption is present.

The complete source remains native-pending. Its block certificates are proposed kernel proofs, not already compiled certificates. Required acceptance is the unchanged strict compile, official SAME-object replay and full imported type/axiom audit. Any actual diagnostic must be preserved before a repair. No native gate, workflow, original evidence object or root-owned branch is changed by this packet.

## Preserved original failure

The exact134433-byte ORIGINAL_FAILURE.json at0b4420f74793dc236e7f6521778489158b33744a was read and its SHA2568ea172dd1da6ed6e329e4fb0d55ef53d525aa49cfeaee4946f03d5502e2fb22d verified. It preserves run51764412788/job160026870004/headed561dafa1127bfff4a86b0cfb52245c4a0329cc, the sole01-compile stage at1199.375497999 seconds, interrupted=true/timed_out=false/returncode-9, empty compiler log, all4 objects absent and3 later targets unstarted. ORIGINAL_FAILURE_BINDING.json copies the exact original stage and links the preserved full log; no job log or artifact was downloaded again. No OOM, mathematical counterexample, or measured declaration bottleneck is inferred.
