# Actual phase53 consequences: shared high ports and a bit projection

Status: LEAN-VERIFIED by the original combined canonical receipt. Maintenance outcome is recorded separately by the workflow.

This project contains exactly three new modules and six registered endpoints. It preserves the exact source reviewed at Ports commit82f900d3540245a667037f3500efac76e0f4e661 and Bits commit6a5bc846049939c09ece0d9b7273eb6b668b616f. The source-era comments and intake records remain unchanged. Their draft labels record their historical state; only this project's eventual original canonical receipt can establish acceptance of these new modules.

## Original-cap high-port history

For the original `capsB width rows=true`, width at least3, and each independent `k:Fin3`, let `t=53+80*k.val`, `z=(rows.getD t []).getD 2 0`, and `r=z%10`. Define u, v and w to be the depth3 high carries of the actual rows at t, t+2 and t+3. Each carry is computed from the same actual row's omitted reversed suffix.

The proposed endpoint `W20ScalarT240.OuterThird53Ports.caps_high_port_history` gives:

| r | Necessary actual carries |
|---|---|
|0|v=0|
|1|u=0, v=1, w=0|
|2|v=1|
|4|u=1, v=0|
|5|v=u, and u=1 implies w=0|
|6|u=1, v=1|
|7|u=0, v=1|

The adapter retains the original four shared prefix edges with lengths3,3,3,3,2, the accepted middle prefixes [7,6] and [14,12], all original head guards, and the accepted actual second57 domain {2,7,9}. Width3 includes the genuine empty omitted suffix. It does not identify rows separated by80 or substitute independent ports for the same-row physical carries. The finite interfaces are `history_of_check` and `history_of_four_edges`.

With width at least4, let x be the actual fourth coefficient at t and a the same row's high carry at depth4. The physical identity u=(x+a)/10, a<=1 yields the proposed endpoint `caps_fourth_obstructions`: r in{4,6} implies x>=9 and x=9 implies a=1; r in{1,7} implies x<=9 and x=9 implies a=0. Boundary9 remains explicit. The later coherent fourth-column whitelist is a separate research direction and is not included here.

## Exact bit projection of the accepted joint support

The already accepted joint53 theorem gives y=10 with z in{0,1,2,4,5,6,7}, or y=14 with z in{10,11,12,14,15,16,17}. Let bit i of a natural value n mean (n/2^i)%2. The proposed `W20ScalarT240.OuterJoint53Bits.joint_pair_bit_predicate` projects that support to

`y[2] = (z[3] OR z[4])`.

The endpoint `caps_bit_predicate` applies it directly to the actual second and third coefficients at53,133,213 under original capsB and width>=3. It is a necessary projection, not a converse characterization of the fourteen joint pairs.

The complete inactive packet is retained at `research/boundaries/w20-t240/joint-prefix-phase53-bit-projection/`: exact original input archive, unchanged bit-helper reference, emitter, six mapping entries, nine-clause output and control receipt. Run51583238352/job159430217985 completed24 Boolean checks and72 original-domain-pair checks, with36 satisfying and36 rejecting domain pairs. It made no solver, propagation, prefix-census or Lean call. These controls bind the Boolean encoding; they do not replace Lean acceptance or activate a constructor input.

| Actual phase | Second/third original IDs | SAT literals y[2], z[3], z[4] |
|---|---|---|
|53|1220,1221|5358,5363,5364|
|133|3060,3061|13431,13436,13437|
|213|4900,4901|21513,21518,21519|

The output contains nine necessary clauses,242 bytes, zero new variables, SHA256 c21451e7c30800e3ee2b1953cba1eeb7145b9fd2fea37be5e407ad62173bab9f. Its status remains INACTIVE. This gate never runs the emitter again and never edits a native input.

## Verification and permanent evidence

The single prepared workflow builds only the three new modules serially, with1200 seconds and8GiB per file, then bounds the unchanged canonical verifier to1200 seconds total. The required first receipt contains exactly3 fresh official kernel replays,0 reused new-module keys,6 endpoint audits and no errors. Allowed axioms remain propext, Classical.choice and Quot.sound.

Before building, the gate restores only five existing accepted dependency keys from the original53/57 and joint53 permanent archives, after checking both full archives, receipts, current source bytes and object keys before any ledger write. All five keys must still match after the builds. Previously accepted mathematical work is not recounted as new.

On mathematical success, the workflow commits and normally pushes the original receipt, all three exact sources and nine compiled objects, their hash receipt and an acceptance record to the isolated research branch BEFORE catalog/reference/checkpoint/preservation maintenance. A later maintenance failure cannot erase that accepted object checkpoint. Partial evidence is retained on every outcome. No verifier, policy, toolchain or Lake configuration is changed.

Independent source reviews are retained under `research/boundaries/w20-t240/outer-third-phase53-symbolic-review/outer-third53-ports-82f900d3/` and `research/boundaries/w20-t240/joint-phase53-bit-literal-review/joint53-bits-499af673/`. The earlier actual joint diagnostic is already present at `research/boundaries/w20-t240/joint-prefix-phase53-through61-diagnostic/`; no census is repeated.

These are necessary restrictions on accepted caps. They supply no cap witness, SAT/UNSAT verdict, all-width exclusion or resolution of P196.


## First compiler failure and source repair

Run51588123133/job159446485881 failed the first finite build (six missing Decidable instances and one rewrite under unreduced lets). Artifact17769221520 and the complete log are retained; no new endpoint was accepted. The exact repair unfolds JointPair/CarryHistory before each closed check and zeta-reduces fourPrefixB before rewriting. Bits also unfolds its BitPredicate before the closed checks; it was not reached in the failed run. The new source pins and original source/hash ancestry are recorded in REPAIR_51588123133.json. All definitions, public statements, actual Ports adapter, accepted dependencies, workflow and policy are unchanged. Await the sole successor gate; no constructor input change.
