> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/w20-t240-spatial-seam/README.md).

# Synchronized W20 and rec0 profiles in ordinary decimal orbits

**Checked conditional correspondence.** This research checkpoint is outside the active Lake library. The reference is main `24312e308a8bac32b6d3105f1531c98e688690c3`. No witness, exclusion, 196 entry or P196 verdict is claimed.

**Review guide.** The original W20 criterion and the arbitrary-centre rec0 criterion have distinct hypotheses. The [all-time reconstruction](W20Spatial/OrbitRead.lean.in), [shorter rec0 cutoff](W20Spatial/RecLimit.lean.in), [simultaneous residue preservation](W20Spatial/Representative.lean.in), [finite stream comparison](W20Spatial/Window.lean.in) and [finite comparison to 196](W20Spatial/Probe.lean.in) are the main downstream results. The [evidence summary](evidence/verified.log) maps all 29 modules to their 108 imported endpoint audits. Each source is stored with the final .in suffix to keep the checkpoint outside the active library.

A column is a function of all 240 times. At time i its source is x(i) and its target is x((i+1) mod 240) in that very same column. A cut carries one port per time. Each port holds both directional carry bits and one digit. On an odd edge the digit is zero. At stationary overflow it is the preceding reflected high digit. On a moving edge the previous target coefficient d and high digit h must satisfy h+b=d, where b is the next normalized low digit, including the terminal scalar. This equation rejects an impossible negative difference. It also avoids guessing separate output words for successive times.

## Exact statements

- `W20Spatial/Port.lean.in` proves `bind_iff` and `aligned_cons`. These justify the compressed delay for arbitrary bounded low digits.
- `W20Spatial/Edge.lean.in` proves `word_cons`, `word_nil` and `edge_iff`. One link consumes exactly one source and successor coefficient. The original edge is equivalent to its width checks and the residual word relation at a physically anchored left port. Termination checks both right carries and the remaining scalar or cropped digit.
- `W20Spatial/Trace.lean.in` proves `trace_iff`, `caps_table_iff`, `table_columns`, `caps_iff` and `construction_iff`. This is an exact correspondence with the original `W20ScalarT240.capsB`, including the 239 to 0 link and all 240 independent rows. The original `Construction` keeps width at least 23. The ordinary decimal consequence can be consumed via the existing `W20ScalarT240` assembly at its original hypotheses. No ordinary starting value is supplied here.

## Reproduction and custody

Use Lean 4.19.0 and the official lean4checker v4.19.0 at e11f65c651edd58d68ba260015d2bfde5102cd7f. From this directory set ROOT to the repository root and LEAN4CHECKER to that executable. The restoration script checks the source and object bytes against the main archive. Its seven inputs were imported unchanged, without compiling or replaying them. Build and replay only the new modules in order, then run their complete imported type and axiom audits.

```sh
work=$(mktemp -d)
export LEAN_PATH="$work/build:$work/provider"
mkdir -p "$work/build/W20Spatial"
python3 restore.py "$ROOT" "$work/provider"
mkdir -p "$work/src/W20Spatial"
for src in W20Spatial/*.lean.in Audit*.lean.in; do
  cp "$src" "$work/src/${src%.in}"
done
cd "$work/src"
for name in Port Edge Trace Code Shorten Width Inverse Graph Canonical Packet Certificate; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

The provider hashes are in `evidence/provider.log`. The exact invocations, elapsed times, source, log and object hashes are in `evidence/attempts/*/receipt.json`. Compiler, checker and imported audits succeeded for p02/p03/p04, e02/e03/e04, t04/t05/t06. The audit logs give the individual axiom lists. Their union is propext, Classical.choice and Quot.sound. Earlier elaboration failures p01, e01, t01 and t02 retain their exact source and output. No failed source is imported.

## Checked width reduction

For every actual accepted cap of width w, choose nonnegative margins m and n with 0 < m+n ≤ w. `W20Spatial.compress_caps` in `W20Spatial/Width.lean.in` produces another original accepted cap of width v with m+n ≤ v ≤ w and v < m+n+160^120. Both margins of every row are literally unchanged. The new table is built by deleting the same columns from all 240 rows. Taking m=23 and n=0 gives `bounded_construction_iff`, a finite upper bound for the original existence problem. This bound is far beyond direct enumeration.

At a legal cut an even row has four carry pairs and ten possible delays. The following odd row has four pairs and zero delay. `W20Spatial/Code.lean.in` proves that the 120 consecutive even/odd pairs have an injective encoding below 160^120. `W20Spatial/Shorten.lean.in` chooses a shortest accepted sublist of an interior interval before a fixed suffix. Each step of this minimal interval consumes a fresh code, including a distinct final cut. The smaller `shorten_with_cover` theorem can use a supplied list covering just the profiles of sublists feeding that suffix.

Successful compile, checker and imported audits are c04/c05/c06, s02/s03/s04 and w07/w08/w09. The nine additional audited endpoints use only propext, Classical.choice and Quot.sound. Original elaboration failures c01, s01, w01 and w04 are preserved with their source bytes. The physical result is existential. It makes no assertion that a particular local edge or path occurs in an actual orbit starting at 196.

## Unique reconstruction and executable graph checker

Two adjacent physical profiles determine at most one entire column. At each moving time t the low digit equals the delay in the left profile. With the left low input and right low output, this fixes the source coefficient directly. Between moving times invert the stationary or aligned equation from its known successor. At most three inverse steps are needed, even across 239 to 0. `W20Spatial/Inverse.lean.in` proves `rebuild_eq`, `link_unique` and `labelled_iff`. The algorithm rechecks every local equation after reconstruction. Invalid candidate profiles cannot force acceptance by truncated subtraction or division.

`W20Spatial/Graph.lean.in` supplies `checkB`, a Boolean checker taking only the further port profiles after a fixed left boundary. `original_iff` recovers exactly the submitted row table via `rowsOf` and `check_sound` supplies the original `capsB` implication. `bounded_profiles_iff` keeps both the original lower bound and the finite upper bound above. The endpoints do not assert feasibility.

The successful compile, checker and imported audits are i04/i05/i06 and g01/g02/g03. These 13 additional endpoints use only the three standard axioms. The original i01 elaboration failure is preserved. All 34 public theorems through this checkpoint have complete imported type and axiom audits.

## Reverse uniqueness and finite representation

The reverse implication is now checked as well. In `W20Spatial/Canonical.lean.in`, the remaining physical suffix fixes the high carry. The labeled step fixes the next low carry, and both fix the delayed digit. Hence `check_unique` gives at most one passing list of profiles decoding to a given literal table.

`W20Spatial/Packet.lean.in` proves that the legal profile type is represented losslessly by a function from Fin 120 to Fin 160. The symbol for each even/odd pair records the even low, even high, odd low and odd high bits in positions 0 through 3, followed by 16 times the even delay. The odd delay is zero. The decoder is total on that alphabet and both inverse laws hold on the stated domains.

These eight new endpoints brought the checked total to 42. Successful compile, checker and imported audit receipts are a04/a05/a06 and b04/b05/b06. Failed first attempts a01 and b01 retain their full sources.

## Exact packed certificates and a carry restriction

`W20Spatial/Certificate.lean.in` proves `exact_table_iff`. An original accepted row table of width w corresponds to exactly one passing list of w packets that decodes to the literal table. Conversely such a list certifies those rows. In `finite_certificate_iff`, the original Construction is equivalent to a successful packet list of length at least 23 and strictly less than 23 + 160^120. The test uses one and the same list to recover every row and every temporal successor. This is a finite criterion, with no successful list known here.

`W20Spatial/Collision.lean.in` imports the main FinitePrefixCertificate.Core unchanged and derives `fin_collision`, an ordered collision on Fin (n+1) for a function into Fin n. Its source and object digests are in `evidence/core.log`. This independent adapter has no W20 or scalar hypothesis.

[Cut](CUT_STATUS.md) proves a necessary carry restriction on three successive arbitrary spatial links. It consumes the earlier two-column theorem with the exact change of spatial position at a moving edge. This is independent of any assumption of global entry or realizability.

The five Certificate endpoints passed f01/f02/f03. Collision passed k01/k02/k03. The three Cut endpoints passed l07/l08/l09. These bring the total to 51 imported type and axiom reports. The union of the axiom lists is unchanged. The original l01 attempt used two distinct P196 paths which hid the NumericBridge dependency. The next attempt l04 was interrupted before a receipt or object appeared. l07 uses the original source with a shared P196 root. The original unqueued commands are in their receipts. The current `run.py` serializes new jobs with a filesystem lock.

For the separate Collision and Cut modules, set CORE_LIB to the verified main object root named in `evidence/core.log` and PREFIX_LIB to the checked CarryCut and prefix object root described in [PR 545](https://github.com/taco-jpg/p196-algorithm/pull/545). Verify those hashes against `evidence/carry.log` and `evidence/aux-provider.log`. Continue from the directory in the shell block above.

```sh
export LEAN_PATH="$work/build:$CORE_LIB"
lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/Collision.olean" W20Spatial/Collision.lean &&
"$LEAN4CHECKER" W20Spatial.Collision &&
lean -j1 -DwarningAsError=true AuditCollision.lean || exit 1
mkdir -p "$work/merged/P196"
for dir in "$work/provider/P196"/* "$PREFIX_LIB/P196"/*; do
  ln -s "$dir" "$work/merged/P196/" || exit 1
done
export LEAN_PATH="$work/build:$work/merged:$PREFIX_LIB"
lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/Cut.olean" W20Spatial/Cut.lean &&
"$LEAN4CHECKER" W20Spatial.Cut &&
lean -j1 -DwarningAsError=true AuditCut.lean || exit 1
```

The entire checkpoint is excluded from the active library. Repository-wide integration gates remain separate from these direct Lean checks.

## A safe test using just two neighboring profiles

[Filter](W20Spatial/Filter.lean.in) proves `right_loop` on any right-accepting profile. A scalar self-loop supplies missing links at the final two positions. Thus `live_pair` makes the three-link restriction necessary for every pair along every accepting suffix. If an accepted adjacency fails this restriction, `pair_rejection` rules out **all** suffixes from its second vertex. `filteredCertificate_eq` proves exact Boolean equality on all packet lists, including rejected ones. `filtered_table_iff` retains unique literal readback. This permits early rejection without proving a runtime speedup.

[Sharp](W20Spatial/Sharp.lean.in) provides an explicit witness to strictness. Its two source columns repeat (2,11,3,10,1,9,9,10) and (18,9,9,13,8,9,9,18) over 240 times. Both spatial adjacencies pass, with all three vertex profiles legal. At i = 2 the first pair fails the new constraint. There is no accepting suffix from the second profile and no legal third edge from the third profile. This is an interior example. Its first profile is not required to equal the physical left boundary. The formal proof checks all eight residue classes, including the 239 to 0 seam.

Run the following after the Cut commands with the same merged import root.

```sh
for name in Filter Sharp; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

Successful compile, official replay and imported audits were m04/m05/[m06](evidence/attempts/m06/output.log) and n01/n02/[n03](evidence/attempts/n03/output.log). Failed m01 is preserved. The ten new audits bring the total to 61, with the same three standard axioms.

## A necessary condition on a single profile

[Single](W20Spatial/Single.lean.in) proves `two_link_bound`, `trace_single` and `walk_single`. For any profile q admitting a terminating suffix, take its four consecutive ports a,b,c,e starting at time 2 modulo 4. If a.lo = 0, a.delay = d + a.hi, b.lo = b.hi = 1, and 0 ≤ d ≤ 3, then

```text
c.hi = 0
c.delay + e.hi ≤ 2d + 2 + c.lo
```

No incoming edge or global width is needed. In the extremal case on the two tracked coefficients, the second coefficient vanishes. Its high carry and its low digit into the following time both vanish, so equality forces the last high bit to be zero. This is where the original two-column theorem from #545 is stronger than a bound on just the first coefficient. The scalar self-loop supplies missing links on both short terminal suffixes.

Continue with the merged imports used by Filter.

```sh
lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/Single.olean" W20Spatial/Single.lean &&
"$LEAN4CHECKER" W20Spatial.Single &&
lean -j1 -DwarningAsError=true AuditSingle.lean || exit 1
```

The three endpoints passed o01/o02/[o03](evidence/attempts/o03/output.log), for 64 audited endpoints and the same three standard axioms.

## Improved width bound from the one-profile constraint

[Rank](W20Spatial/Rank.lean.in) ranks the stationary pair first. Eight special values correspond to the four values of d with either high carry. The following moving pair gets 24, 40, 56 or 72 slots respectively, with both odd low carries included. Each other leading value permits 160 slots. The total is 152·160 + 2·(24+40+56+72) = 24704. The checked theorem is an injection on compatible legal data. It does not assert that every code can occur.

[Compact](W20Spatial/Compact.lean.in) groups the 240 times into 60 blocks, ending in the block (238,239,0,1). The resulting code is injective for profiles with any terminating suffix. `capacity_gain` proves 8·24704^60 < 160^120 without axioms. [Reduced](W20Spatial/Reduced.lean.in) transfers this code to the original minimum-sublist proof by using one preimage for each occupied slot. This is a mathematical cover, not a practical enumeration.

The new `reduced_caps` preserves any two fixed outer lists of columns of positive combined length and gives fewer than 24704^60 interior columns. The original Construction holds iff an accepted table of width **23 ≤ w < 23 + 24704^60** exists, equivalently a passing filtered packet list in this same length range. This remains far beyond feasible enumeration. These are theorems about the original scalar cap and do not presuppose that it is realizable.

Continue after Single with the same merged imports.

```sh
for name in Rank Compact Reduced; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

The original failed r01 is preserved. Successful compile, replay and complete imported type and axiom audit receipts are r04/r05/[r06](evidence/attempts/r06/output.log), u01/u02/[u03](evidence/attempts/u03/output.log) and v01/v02/[v03](evidence/attempts/v03/output.log). The twelve additional endpoints bring the total to 76 with no axioms outside the standard three.

## Physical transfer to arbitrary complete rec0 returns

The next three modules use the [verified rec0 modules at 7b073b4c](https://github.com/taco-jpg/p196-algorithm/tree/7b073b4c50c5c49f497c19990aba178fddeae24c/research/checkpoints/rec0-rotation) without modifying them. No scalar tail, terminating profile, input symmetry assumption or conjectural shield is needed. Assume the original `Rec0Rotation.InnerCycle F` and q ≥ 1.

1. [Physical](W20Spatial/Physical.lean.in) identifies both carries and both reflected digits in the adjacent `record` functions with the exact local Step. This uses a bounded symmetric source word and an interior position p with 0 < p and p+1 < length.
2. [OrbitLink](W20Spatial/OrbitLink.lean.in) discharges those premises for every u < length(F 1). The arc from profile F u to profile F (u+1) reads the actual coefficient at `place j i + u` in `run (F j) i`. The next target moves by `moveAt i`. At each eighth step, removing the full tiles on both sides gives the literal next centre. The last edge uses F 30 = F 0. Consequently `orbit_rebuild` recovers all 240 coefficients exactly. For u+1 < length(F 1), `orbit_single` gives the one-profile constraint even though these centres have no scalar right boundary.
3. [OrbitRead](W20Spatial/OrbitRead.lean.in) proves `W20Spatial.Realization.one_seed_all_columns`. Set N = val 10 (template 0 q (F 0)). For every n ≥ 0, take the canonical decimal digits of the nth ordinary reverse-and-add iterate of N and add them to their reflection pointwise. For every u < length(F 1), the zero-based entry with index

   ```text
   39 + 20q + 18 + floor((n+4)/4) + u
   ```

   is exactly the reconstruction from the two adjacent profiles at time (n+1) mod 240. The equality is to `some`, so no default is permitted. One seed works for all n and all u. Its positivity and all-time safety use the existing `cycle_seed` theorem. The affine index comes from cancelling the whole-tile gains against the residual offset. This proves physical correspondence for a supplied cycle. It neither constructs F nor equates N to 196.

### Reproduction for this transfer

Build the earlier new modules as above. Use the existing verified object roots in [the rec0 proof record](https://github.com/taco-jpg/p196-algorithm/blob/7b073b4c50c5c49f497c19990aba178fddeae24c/research/checkpoints/rec0-rotation/Result6b.md). REC_SRC contains the rec0 modules, REC_LIB its P196 import root, and PREFIX_LIB is as above. All 14 source blobs in [the input hash log](evidence/rec-provider.log) matched the specified immutable commit. The carry foundation object shared by the two providers was compared byte for byte. No earlier accepted proof was recompiled.

```sh
mkdir -p "$work/rec/P196"
for d in "$REC_LIB/P196"/*; do ln -s "$d" "$work/rec/P196/" || exit 1; done
for d in "$PREFIX_LIB/P196"/*; do
  if [ "$(basename "$d")" = Foundations ]; then
    cmp "$d/LychrelDigitSums.olean" "$REC_LIB/P196/Foundations/LychrelDigitSums.olean" || exit 1
  else
    ln -s "$d" "$work/rec/P196/" || exit 1
  fi
done
export LEAN_PATH="$work/build:$work/rec:$REC_SRC:$PREFIX_LIB"
for name in Physical OrbitLink OrbitRead; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

The nine new results bring the total to 85 audited endpoints. Successful receipts are z04/z05/[z06](evidence/attempts/z06/output.log), y01/y02/[y03](evidence/attempts/y03/output.log) and x04/x05/[x06](evidence/attempts/x06/output.log). Earlier z01 and x01 versions are preserved. The only axioms are propext, Classical.choice and Quot.sound.

## Reduced search for arbitrary complete rec0 returns

[Interior](W20Spatial/Interior.lean.in) uses the exact #546 profiles and the new single-profile bound only at cuts with two following physical links. For B = 24704^60, cuts m through m+B collide whenever length(F 1) exceeds m+B+1. At length greater than 2(m+B)+1, both matched cuts meet the paired-excision margin. The existing `Rec0Rotation.shorten_cycle` then supplies a strictly shorter complete cycle.

[RecLimit](W20Spatial/RecLimit.lean.in) proves `trial_margin`. For each passing C and m ≥ 0 there is a passing sublist D with the same length parity, the same first and last m entries and length at most 2(m+B)+1. In particular, `rec0_reduced_iff` proves the exact equivalence

```text
(∃ D, wordIter 240 (template 0 240 D) = template 0 243 D)
   ↔ Rec0Rotation.seek (24704^60) Rec0Rotation.halfTest = true.
```

The test is unchanged from #546. This reduces the upper cutoff on the half-centre by more than eightfold. The bound remains beyond practical exhaustive evaluation. `reduced_seed` applies the all-time readback to the cycle recovered from the reduced D at reserve one. The new seed may differ from the original. Neither a passing input, a Boolean verdict at the bound nor a result for 196 is asserted.

Use the same rec0 verification environment immediately after OrbitRead.

```sh
for name in Interior RecLimit; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

Successful receipts are aa01/aa02/[aa03](evidence/attempts/aa03/output.log) and ab04/ab05/[ab06](evidence/attempts/ab06/output.log). The first ab01 elaboration is preserved. There are now 91 imported endpoint audits, all within the three standard axioms.

## A single bounded representative for a growing decimal residue

[Residue](W20Spatial/Residue.lean.in) proves `matched_prefix` and `matched_residues` for one synchronized deletion. For any positive reserve q, time n and chosen nonnegative m, put

```text
P(q,n,m) = 39 + 20q + 18 + floor((n+3)/4) + m.
```

At a matched pair u < v with m ≤ u and 2v+2 ≤ length(F 1), deletion preserves the first P(q,n,m) raw coefficients of the full word for every n. The proof uses the original physical excision theorem simultaneously on each run. Evaluating the raw coefficients modulo 10^P then transfers that equality to the actual decimal integers, with carries included.

[Representative](W20Spatial/Representative.lean.in) iterates this result. For any supplied InnerCycle F and m ≥ 0, one passing C of length at most 2(m+24704^60)+1, with the original parity, preserves these residues at **every** positive reserve and every time. Specifically use the two seeds from F 0 and recovered C 0 in the same phase-zero template at reserve q. The residue at time n of their ordinary decimal orbits agrees modulo 10^P(q,n,m). The seeds may differ. Equality of the higher digits is not asserted. The same C works simultaneously for all times and reserves.

`residue_property_iff` restricts any predicate on cycles stable under this agreement to trials at the bounded length. It does not decide an arbitrary predicate. These theorems are conditional and supply no witness for the underlying return.

Use the same rec0 verification environment after RecLimit.

```sh
for name in Residue Representative; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

The successful receipts ac01/ac02/[ac03](evidence/attempts/ac03/output.log) and ad01/ad02/[ad03](evidence/attempts/ad03/output.log) add six imported audits, for 97 in total under the three standard axioms.

## Finite comparison of two complete residue streams

[Scale](W20Spatial/Scale.lean.in) cancels the common lower word in the congruence and proves that the repeated high tail stops affecting it once the cut lies inside the available word. [Window](W20Spatial/Window.lean.in) proves the following exact test on two supplied complete cycles F and G.

For Q ≥ 1 and m ≤ min(length(F 1),length(G 1)) + 20Q, equality at all times and all positive reserves with the modulus 10^P(q,n,m) is equivalent to equality at times 0 through 239 for q = 1 through Q. Any later 240-step block increases the reserve by three. At sufficiently large reserves the equality test is independent of additional tiles. Thus Q = max(1,ceil(m/20)) always suffices, even for empty centres. Q = 1 suffices if m is at most 20 plus the length of the shorter centre.

This compares the two growing sequences of low residues. It assumes both cycles are complete. It does not turn a finite comparison to a general external sequence into an all-time comparison.

Use the same rec0 environment after Representative.

```sh
for name in Scale Window; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

Successful receipts ae01/ae02/[ae03](evidence/attempts/ae03/output.log) and af01/af02/[af03](evidence/attempts/af03/output.log) add eight complete endpoint audits, for 105 with the same three standard axioms.

## Testing a finite segment of the actual 196 orbit

[Probe](W20Spatial/Probe.lean.in) proves `seek_stream_iff`. For any Boolean predicate on the growing low residue stream from one supplied cycle, the existence question is equivalent to a search over half-centres of length at most 24704^60 + m. The same candidate passes the original trial and all tests on the resulting stream. The stream's first index r denotes reserve r+1.

For q ≥ 1, `probe196_iff` says that `probe196 m q t k = true` iff **one** complete InnerCycle F satisfies the following condition at every n < k. The nth ordinary iterate of seed(F,q) and the (t+n)th ordinary iterate of 196 are congruent modulo 10^P(q,n,m). A negative test would exclude exact entry at time t into that phase-zero seed family at reserve q. A positive test establishes only the sampled congruences. No full search is evaluated, no entry is proved or excluded here, and no P196 verdict follows.

After Window, use the same rec0 import paths. The checked build used a data-size limit and the receipt records the exact command.

```sh
prlimit --data=1400000000 -- lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/Probe.olean" W20Spatial/Probe.lean &&
"$LEAN4CHECKER" W20Spatial.Probe &&
lean -j1 -DwarningAsError=true AuditProbe.lean || exit 1
```

Successful receipts are ag07/ag08/[ag09](evidence/attempts/ag09/output.log). The original ag01 command ended with signal 9 after 192 seconds and no diagnostic. The revised source puts the symbolic argument last in the large sum to limit reduction during elaboration. The cause of the original kill is unknown. An attempted command ag04 stopped on the unrecognized max_memory option. Both failed inputs and outputs are preserved. No failed source enters the accepted import graph.

## Evidence consistency

From this checkpoint root run `python3 verify_evidence.py` to check successful source and output hashes, matching object hashes across the three stages, failed inputs, the number of type checks, and the exact public theorem names in the imported axiom reports. To also compare the original local objects, pass their build directory. The recorded invocation was `python3 verify_evidence.py ../build` from the materialized source folder. [The full receipt check](evidence/verified.log) reports 29 sets of successful receipts, 108 public theorem audits, 19 retained failed inputs and one interrupted job without a receipt. The axiom union is Classical.choice, Quot.sound and propext. This checks recorded evidence only. The compiler and official replay commands above provide independent reproduction.
