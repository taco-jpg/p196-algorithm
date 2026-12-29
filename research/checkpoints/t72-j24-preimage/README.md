# T72/J24 final splice, exact inverse

This inactive checkpoint is based on main `24312e308a8bac32b6d3105f1531c98e688690c3`. All new declarations are in namespace `T72Preimage`. Checked modules are stored as text outside the active Lean build.

## Checked scope

* `T72Preimage.last_iff` in T72Odd proves an equivalence for every target list Y. A bounded source X exists with the **original** phase-71 `mwNextJ` splice to U72 ++ (Y ++ V72) exactly when the two-direction carry automaton reaches (0,0) from (0,0) on Y. It imports `V3JunctionTail.odd_splice_iff` and `right_carry`. Each adjacent pair of ports (a,d) and (c,b) reconstructs a single candidate coefficient x from 2x = y + 10c + 10d − a − b, then checks both actual carry recurrences and the output. `reads_cons` and `run_spec` establish whole-word soundness and completeness.
* `T72Preimage.padded_last_iff` in T72Cut proves that for every J, every positive number of copies of U0 before J and every number of copies of V0 after J, the full last-edge test reduces exactly to `accepts J`. The entrance states are (0,0) and (1,0), and the unique accepting state is (0,0). The literal retained case is m = 5, n = 30, which adds 120 and 90 cells. `no_early_018` rejects every J starting with the three coefficients 0, 1, 18, with arbitrary continuation.
* The test is complete for the last splice. A surviving J still needs a consistent earlier trajectory with the same initial junction. Neither a 72-step witness nor a P196 conclusion is supplied.

## Reproduction and evidence

In an isolated directory, use the exact base above and the pinned Lean 4.19.0 toolchain. Start LEAN_PATH with a directory `lib` containing the checked import closure of `P196.V3JunctionTail.OddSplice`. Copy the files from `src/*.lean.txt` to `src/*.lean` with the final .txt removed. For each M in the order T72Odd, T72Cut execute the following, with the matching successful evidence directory in D.

```sh
export LEAN_PATH="$PWD/lib"
lean -j1 -DwarningAsError=true -R src -o "lib/$M.olean" "src/$M.lean"
lean4checker "$M"
lean -j1 -DwarningAsError=true "$D/Audit.lean.txt"
```

All three commands exited 0 for T72Odd/02 and T72Cut/01. The corresponding `record.json` files give exact commands, input and output hashes, and times. The independent checker is silent on success. The imported audits report [propext, Quot.sound] for seven endpoints and [propext, Classical.choice, Quot.sound] for no_early_018. The earlier elaboration failure in T72Odd/01 is retained as failed evidence. The helper scripts preserve the site-specific invocation and object providers.

## Duplicate-free enumeration

`T72Enumeration/01` compiled, replayed and passed its imported audit on the object with SHA-256 `3ece6abf19ef1925c486e7fb783ce7a62b96b106434c43a2ddb2ad2a748efa7d`. Use it after T72Cut in the same command sequence. The six additional endpoints show that the full list represents exactly the bounded words of length n, without multiplicity, and the selected list represents exactly the ones with a physical final predecessor at six outer and thirty inner tiles. `kept_next` is a recurrence over target words, so it counts a word once regardless of its number of predecessors.

## Count and consumer status

T72Census/01 failed on one redundant tactic. The corrected T72Census/02 source compiled under Lean 4.19.0. The official checker exited with signal 9 after 273.345 seconds. The original empty replay log and negative exit record are preserved. Treat both numeric endpoints as pending separate replay and imported audit. The source gives all 16 subset rows over 19 letters and all target counts through length 24. Its finite checks are over the actual `step` and the imported `kept_next` recurrence.

T72Pair and T72Orbit are work in progress, stored outside the build. T72Pair tracks the delayed high digit through phase 70 and simultaneous phase 71 normalization. T72Orbit proposes a direct ordinary and raw return consumer. The second import log records the recovery of the missing TraceBlock04 and TraceBlock05 objects before a new SIGKILL at TraceBlock06. These drafts have no verification credit.

## Earlier dependency checkpoint

The direct consumer from `V3FiniteReturnBridge.orbit_splices` needs additional imports beyond both completed modules. The original preparation log preserves a SIGKILL at P8SharpShield.TraceBlock04 during host contention. Neither completed module imports that block. The partial import manifest includes preparatory work solely for the later consumer. No full-build, catalog, or active registry claim is made for this isolated checkpoint.
