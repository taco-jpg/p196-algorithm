# Complete zero-orbit guards and learner preflight

P196 remains unresolved. This checkpoint contains checked necessary guards for a candidate Boolean DFA, with no passing certificate or new decimal reverse-and-add orbit.

## Final-product scope correction

**Apply these guards to the same final transition table used by the certificate checker, after every monitor/refinement product. A raw learner collision can be repaired by such a product and does not justify pruning that raw learner.** Researcher532 identified this scope error in Serotine15009. The earlier generic Lean statements remain valid and unchanged.

Both `learner_guard.install` and `add_split_constraint` now require the explicit keyword `table_stage="final_product"`. The installation callback must already receive that complete final table. The SAT callback must constrain reached states of the SAME final transition model; projection into raw learner variables is unsupported without a separate soundness argument. The keyword is a caller contract, not a proof that an arbitrary supplied matrix has the required provenance.

Only the legacy Python `native_completion` interface is supported. A module exposing only the current C++ `solve_terminals` interface is explicitly rejected. No live learner adopted the older adapter. Its prior fixture established callback routing only, not correctness of the chosen product stage. Researcher532's current product already separates the zero-padding families via528's guard, so no redundant test or old product restart was requested.

The new adapter receipt records nine missing-stage, raw-stage and unsupported-interface rejections, all passing. Original blocked/surviving final-table fixture routing remains correct: zero callback invocations for the blocked table, one preserved invocation for the surviving table. Actual solver and native-product calls remain zero. The old source, test and receipt are preserved byte-exact under `attempts/*.before_final_stage`. FINAL_PRODUCT_SCOPE.md is the author's original correction. No Lean source, object or acceptance gate changed, and no accepted proof was replayed.

This scope-only continuation extends earlier101 checkpointdf64497794f63d193905906e6585016cb5be5abe. That mathematical checkpoint remains unchanged.

## Continuation: certified cycle stop and executable learner boundary

`Fusion196.CycleZeroGuard.iterate_below_repeat` proves that an explicit equality between orbit visits i<j makes visits0,...,j-1 cover the entire future, including the preceding transient. `cycle_scan_iff_all` and `cycle_scan_eq_linear` justify stopping at the witnessed repeat while preserving the exact all-padding guard. No minimal-repeat premise is needed. `forced_cell_collision_excludes` connects a same-state, same-center collision between one of the five actual196-forced words and either padded family directly to failure of the original certificate checker.

CycleZeroGuard compiled in0.913006939998013 seconds and its exact object replayed in0.45533199499186594 seconds, both exit0. All six endpoint audits contain only permitted axioms. Source SHA256:9eb55c9fc137b44fbb112c686b96e266b91449b9e6eb565fc3f406093db45bf8. Object SHA256:237240b48d18857c0ebd2799add9425f37b0216eb5498c56461cc0c79512cdd6. The failed first cycle elaboration and successful second source/log remain preserved. Earlier accepted gates were not replayed.

`matrix_guard.py` reads the compact learner's row-major, little-endian uint32 matrix with19 columns and initial state0. It records exact matrix hashes and concrete traces, stops its zero scan at the first repeated state, and tests the accepted fork79 separation. Before terminal masks are chosen, it compares negative-family cells against the five forced accepting state/center cells. Therefore its survival result means only that these mandatory collisions were absent; it does not assert equality to the full Lean Boolean guard for arbitrary final bits, closure, safety or a positive certificate. The generic Lean proof and the Python byte/parser/trace bindings retain separate verification statuses.

`learner_guard.py` provides an idempotent native_completion wrapper only for a callback that already receives the complete final product table. A refuted matrix produces a legacy-compatible counterexample and avoids the owned native callback. A surviving matrix calls that callback once with its original arguments. `add_split_constraint` provides the corresponding state-separation words to the caller's SAT learner, removing a common suffix by deterministic continuation. Both entry points require table_stage="final_product" and bind the same final transition model. The caller retains solver and candidate ownership. Installation does not launch a query.

The actual implementation receipt records1280 deterministic comparisons with an independent literal-first-N oracle: all passed, with610 padding exclusions. The119-state survivor fixture is a control for scoped survival, not a certificate. Five positive-word constants matched the accepted source. The adapter fixture verifies the blocked and surviving callback paths, idempotent installation, exact trace receipts and the fork79 split; it executed zero actual native products and zero solver calls. These are executable checks, not new kernel proofs or arithmetic searches. They were not rerun during publication.

The initial implementation confused ordinary addition counts with the existing folded-distance protocol. The preserved correction emits fsnE10, efoC9 and fork79 14, corresponding respectively to ordinary11,10 and15 additions. `attempts/matrix_guard.initial.py`, `constants_review.json` and `fork_constants_review.json` retain the original failure and exact source/protocol comparison. Accepted providers were not rerun. Fork provider: [ArrivalCases at4e4e7132](https://github.com/taco-jpg/p196-algorithm/tree/4e4e71326d086a0f3a09e320d6b62c3c8481cc81/research/checkpoints/actual196-padded-aliases).

No live learner adopted the hook. Researcher532 reviewed its scope; the current solve_terminals interface is unsupported. No owned product was restarted. This continuation extends804f82c23abd36a712212da6d7ccac27fe37c371, reusing unchanged files through that parent. Root301 canonical integration and full repository gates remain pending.

### Exact interfaces

Standalone preflight: `python3 matrix_guard.py /absolute/candidate.bin --output /absolute/guard.json`. Exit2 records refutation; exit0 records necessary-guard survival only.

In the existing launcher, import `learner_guard.install`, call `install(search_module, table_stage="final_product")` only when its native_completion callback already receives the complete final product. The existing owner retains every search invocation. The optional `add_split_constraint(outcome, add, table_stage="final_product")` callback expects add(left,right) to impose distinct reached states of that SAME final transition model, never unproved raw-learner projections. No live learner is launched by this checkpoint.

`bash reproduce.sh cycle` compiles and replays only the new CycleZeroGuard while reusing the two earlier objects. `PADDED_SOURCE=/absolute/PaddedAliases.lean.in bash reproduce.sh checks` reruns the bounded implementation and mocked callback checks in a temporary directory. These commands are available for a justified reproduction; publication did not execute them.

## Earlier checked finite and linear results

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

The original finite/linear checkpoint804f82c23abd36a712212da6d7ccac27fe37c371 extends25c12b3830ed3eb72d296700c05d3310dae935be. This continuation uses804f82c23abd36a712212da6d7ccac27fe37c371 as its sole parent. Root301 owns canonical main integration. No persistent remote branch or main ref was changed for publication. Source/log/object identities and remote commit/tree readbacks are separate from a full repository build.

The sparse clone does not contain every path required by the catalog, reference, checkpoint and preservation audits. Their full repository gates were not run. Canonical integration must run the applicable repository checks in a complete checkout.

reproduce.sh consumes the accepted object directories, verifies retained object hashes, and in cycle mode compiles and replays only CycleZeroGuard. ZeroOrbitGuard, LinearZeroGuard and their accepted dependencies are reused without rebuilding. The earlier two-module reproduction remains in the parent commit. Following executions should reuse this checked result unless a concrete specification or compatibility question justifies a new run.
