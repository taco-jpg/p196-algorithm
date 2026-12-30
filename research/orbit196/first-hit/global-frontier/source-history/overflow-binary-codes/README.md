> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/direct196-overflow-binary-code/README.md).

# Complete binary codes for a nongrowing step before an overflow palindrome

**P196 remains open.** These checked Lean files are an inactive research checkpoint. Their starting point is main `24312e308a8bac32b6d3105f1531c98e688690c3`. They import the checked [whole-word profile, stride balance and quotient](https://github.com/taco-jpg/p196-algorithm/tree/87a23d2c7ad99e94b36859b6b467bb1bcbb070e1/research/checkpoints/direct196-global-overflow-carry). Each public result belongs to `P196.Direct196Overflow.BinaryCore`.

## The two-way correspondence

For width L, read ports 0 through L+1. A code has form 00 w 00 where w is a nonempty binary palindrome of length L−2 beginning in 1. Forbid 101. At odd L = 2j+1 additionally require port j to vanish. By symmetry this also sets port j+2 to zero. The excluded triple 111 at the middle would require an odd sum of a digit with itself.

The three consecutive bits a,b,z starting at i determine the parent coefficient. Equal endpoints give 10b−a and unequal endpoints give 10b+5. The emitted digit is 0 in the first case and 5+a in the second. Thus the resulting pair sum is 0 or 11. The carry is computed from the input by ordinary decimal addition.

[BinaryCode](P196/Direct196Overflow/BinaryCode.lean.txt) proves the necessity `profile_encodes` using the original carry and symmetry theorems. In the reverse direction `decode_admissible` proves physical admissibility, `decode_carry` and `decode_output` recover the actual row, and `digit_mask` and `decode_profile` establish the complete result. No extension beyond the physical ports is constrained.

This addresses the common terminal condition in [the two remaining overflow branches](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/FirstHitReduction.lean.txt). The earlier history of an actual 196 row is a separate requirement.

## Ordinary arithmetic and the actual orbit

[BinaryOrbit](P196/Direct196Overflow/BinaryOrbit.lean.txt) connects the complete digit row to the actual reverse-and-add function. `canonical_iff` characterizes an ordinary clock 01 and a palindrome after two additions by testing the earlier source against its own padded carry sequence. `realize` constructs a positive integer for every permitted code, with the exact width, input sums, output digits and carry sequence. `actual196_iff` applies to any given canonical 196 row at time s. `supplied196_iff` keeps both supplied canonical rows at times t−1,t of width L and t≥1, and replaces the two carries and the terminal hit by the exact earlier-word test. No existence of such a row on the 196 orbit is asserted.

The first attempt left a definitional equality after unfolding the reflected column sum. The accepted version closes it by reflexivity. Both are preserved under logs. To verify this module use name=BinaryOrbit after BinaryCode.

## Exact interior factors

[BinaryEmbedding](P196/Direct196Overflow/BinaryEmbedding.lean.txt) proves `factor_realization`. For every binary u of length k without 101, the padded word 00 1 00 u 00 reverse(u) 00 1 00 has width L=2k+10 and comes from a positive ordinary source followed by clock 01 and a palindrome. The factor is realized at actual incoming carry offset 5 and all k−2 internal triples give exactly the decoded physical coefficients. The construction works for k=0 and k=1 as well.

`isolated_nine_witness` specializes this result to u=00001110000. The earlier input has width 32 and its columns 5 through 13 are [0,0,5,15,9,15,5,0,0]. This demonstrates why an additional ancestor or other constraint is needed to exclude this factor. Compare [the growing-row obstruction](https://github.com/taco-jpg/p196-algorithm/tree/335cffd3d30bc9285684c576775276b1119fe8da/research/checkpoints/overflow-interior-rank). No claim is made that this example is reachable from 196.

Verify BinaryEmbedding after BinaryOrbit.

## Two consecutive supplied rows, with arbitrary widths

[BinaryFrontier](P196/Direct196Overflow/BinaryFrontier.lean.txt) proves `previous_zero` for any canonical n of width W and its supplied canonical successor of width L. If the successor has outer sum 11 then the preceding carry is zero and W=L. An overflow would append a leading 1 and permit outer sum at most 10. The exact `exceptional_iff_matches` now requires neither width equality nor any assumed carry or hit.

For the ordinary 196 source at s and its actual successor at s+1, `actual196_hit_iff` says that a hit at s+2 is equivalent to either every sum at s+1 being at most nine or a code match on the complete earlier source at s. The two options are disjoint by `matches_not_low`. This is a local split at the specified time, independently of any later palindrome.

`conjecture_iff_source_tests` says that for any chosen cutoff through 99, the original conjecture is equivalent to both tests at every subsequent actual source. Each must have a sum at least 10 and fail to match the code. The proof reuses the original check through time 100. It leaves the infinite family unresolved. A separate [all-time digit-sum reduction](https://github.com/taco-jpg/p196-algorithm/pull/517) addresses propagation past the time of a first hit.

The first two Lean attempts failed at width substitution and a congruence application. Both are retained. All three Lean commands for attempt 03 returned zero. A subsequent Python check treated a line break in the last axiom list as part of its name. [The repaired parser](logs/BinaryFrontier-03/check_audit.py) validates the seven original statements and hashes without repeating any Lean command. Run BinaryFrontier after BinaryOrbit.

## Deterministic inverse of the complete mask

[BinaryMask](P196/Direct196Overflow/BinaryMask.lean.txt) defines a scan of a proposed mask m. Start c(0)=c(1)=0. Set c(i+2)=1−c(i) when m(i)=11 and c(i+2)=c(i) otherwise. Require every physical letter in {0,11} and check the recovered ports against Code. Only the proposed mask and its width are used.

`feasible_iff_passes` proves that this test succeeds exactly when some positive n has a canonical step(n) of the proposed width and mask, and the next step overflows to a palindrome. The earlier width is unrestricted. `scan_recovers` gives the exact forced parent sums and intermediate digits. `actual_mask_requires_pass` is the literal-196 necessary test, with no sufficiency claim for membership in that orbit. The original failed indexing and rewrite attempt is preserved under logs. Verify BinaryMask after BinaryFrontier.

## Run census from the physical carry code

[BinaryRuns](P196/Direct196Overflow/BinaryRuns.lean.txt) imports BinaryOrbit and the independently checked [MaskDecoder and MaskPopulation](https://github.com/taco-jpg/p196-algorithm/tree/040154817dc83a3d8d1bab8aac8eced7cdca7fe3). Write R for the number of 01 transitions of the padded parent carries and J for the number of 011 triples. These count one-runs and nonsingleton one-runs respectively. On the entire physical row `run_census` proves

* the number H of intermediate digit fives is R+J,
* the parent sums 5 and 15 occur 2R and 2J times,
* the parent sum 10 occurs R−J times.

`run_mass` gives the ordinary digit sum 11(R+J). `run_decoder` shows that, for an actual supplied 196 profile at time s+N of width L≤18·2^N, the independently verified N-bit weighted carry-count signature and time phase accept a candidate H exactly when H=R+J. The locations of the runs are not recovered by this count. `singleton_parity` reduces the parity of H to the parity of the number of parent sums 10.

The pre-verification draft in pending/run-center-spacing and the failed first compile omitted the BinaryOrbit import. The corrected source passed all gates. Use the new module name BinaryRuns after BinaryOrbit and MaskDecoder.

## Verification

Lean 4.19.0 commit `6caaee842e94`, Std, lean4checker `e11f65c651edd58d68ba260015d2bfde5102cd7f`. Reuse the original Foundation object Git blob `63f80c5d3211e3835241337b7622593246519fb3` from the authorized repository and the three packed provider objects in the linked checkpoint. Place these under the corresponding P196 module names below one import root. The original commands, timings, SHA-256 identities and complete output of compilation, replay and endpoint audit are in [logs](logs). The audit files report the exact statement and axioms for every public theorem. Only propext, Classical.choice and Quot.sound occur, sometimes a subset. An empty successful compile log denotes a silent compiler.

The .lean.txt files deliberately remain outside the active build. Unpack any checked .olean.xz under the matching module path to consume a result without replay. For a fresh check in isolation, restore the .lean suffix, place the module under P196/Direct196Overflow and use the matching audit file. Run these commands once per new module, in the order of the sections here, with the pinned binaries on PATH.

```sh
export LEAN_PATH="$PWD"
name=BinaryCode
p=P196/Direct196Overflow/$name
lean -D Elab.async=false -D warningAsError=true -j1 -o "$p.olean" "$p.lean"
lean4checker -v "P196.Direct196Overflow.$name"
lean -D Elab.async=false -D warningAsError=true -j1 "${name}Audit.lean"
```
