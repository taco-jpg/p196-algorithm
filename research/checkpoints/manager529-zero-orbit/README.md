# Complete finite and linear zero-orbit guards

P196 remains unresolved. This checkpoint contains checked necessary guards for a candidate Boolean DFA, with no passing certificate or new decimal reverse-and-add orbit.

## Exact mathematical result

For a deterministic automaton with its actual finite state count N, every state reached by repeatedly applying one letter occurs among the first N visits, including a transient starting state. `Fusion196.ZeroOrbitGuard.iterate_short` and `run_replicate_short` prove this coverage. `padded_acceptance_short` supplies one common representative j<N for both previously checked padding families.

`zeroGuard_iff_all` proves exact equivalence between the Boolean guard and rejection of `fsnE.word n` and `efoC.word n` for every natural n. The finite guard checks n=0,...,N-1, hence complete zero-run lengths5,...,N+4. The source factors the common prefix as [1,0,0,0], then n repeated zeros, with two fixed trailing zeros in each suffix. Both complete zero runs have length5+n.

`checker_requires_zeroGuard` derives that guard from the original `Agent104.DFASafety.checkBooleanCertificate196 B raw rb=true`, using the accepted `Fusion196.Padded.fsnE_rejected` and `efoC_rejected`. `false_zeroGuard_excludes` soundly rejects a failing candidate before a larger closure product. Passing this guard alone establishes neither closure nor a P196 result.

The second module replaces repeated-prefix construction by a tail-recursive scan. Each visited state tests the two fixed five-letter suffixes and takes one transition on0. `Fusion196.LinearZeroGuard.linear_eq_zeroGuard` proves equality to the first specification for every DFA. `linear_iff_all` preserves the exact all-padding equivalence; `checker_requires_linear` and `false_linear_excludes` connect it to the original certificate checker. The scan performs at most N constant-size state tests. This is the Lean implementation; correspondence with a separate binary-matrix program is not claimed here.

Accepted family source: [researcher528 checkpoint0986ad73](https://github.com/taco-jpg/p196-algorithm/tree/0986ad7390cf083c1535c7f327483c1b56a94e84/research/checkpoints/actual196-padded-aliases). No family proof, original196 trajectory, accepted dependency or defeated reset product was rerun.

## Actual verification

Both new modules compiled using Lean4.19.0, compiler commit6caaee842e94, and their exact resulting objects were replayed by the official checker pinned to upstream e11f65c651edd58d68ba260015d2bfde5102cd7f. ZeroOrbitGuard compiled in1.1903479899920058 seconds and replayed in0.6805695910006762 seconds. LinearZeroGuard compiled in0.8800360869936412 seconds and replayed in0.42764774699753616 seconds. All four operations exited0. The respective six and five endpoint axiom audits contain only `propext`, `Classical.choice` and `Quot.sound`. Final sources contain no sorry, admit, custom axiom or native_decide.

Original RESULT.json, LINEAR_RESULT.json, compiler logs, replay logs, final objects, successful source snapshots and the failed first attempt are retained unchanged. The first failed attempt is not accepted mathematics; its elaboration diagnostics and sorryAx output remain historical failure evidence. Sources use .lean.in so the checkpoint does not activate unchecked or historical source in the verified main tree.

ZeroOrbitGuard source SHA256:6f412044f3efb556363437c190b4228f3d220489f464d1876ddb39262152db88. Object SHA256:39cf466f190b0318be79ede024cf3ac9ca033ef4a8cb2e681d803b5d6e2b5fa6.
LinearZeroGuard source SHA256:085020a302812b34854e4f5aa0617f1bd70aa4cc59f4e6ce09ce4fbf92939895. Object SHA256:310a7751e3ed6965c4152c7af1edee67452e354f623b188796c299859ed25b12.

DEPENDENCIES.json binds the exact26 reused source/object pairs: the accepted25-source closure plus PaddedAliases. REUSE_MANIFEST.json preserves the actual recovery receipt, runtime identities and limitations. The object hashes identify the imported bodies; no newly reconstructed objects are substituted. Local paths in original receipts describe the actual execution environment, not portable installation locations.

## Recovery and publication boundary

This immutable checkpoint extends parent25c12b3830ed3eb72d296700c05d3310dae935be. Root301 owns canonical main integration. No persistent remote branch or main ref was changed for publication. Source/log/object identities and remote commit/tree readbacks are separate from a full repository build.

The sparse clone does not contain every path required by the catalog, reference, checkpoint and preservation audits. Their full repository gates were not run. Canonical integration must run the applicable repository checks in a complete checkout.

reproduce.sh consumes the accepted object directories, verifies retained object hashes, and compiles and replays only the two new modules. It does not rebuild accepted dependencies. Following executions should reuse this checked result unless a concrete specification or compatibility question justifies a new run.
