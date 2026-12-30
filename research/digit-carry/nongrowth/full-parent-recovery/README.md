> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/nongrowing-nine-code/README.md).

# Recovering a full nongrowing parent through its target nines

**Lean 4.19.0 checked in isolation. Decimal 196 remains undecided.** This packet concerns a fixed physical width L and a parent q satisfying the repository's Admissible, carry q L = 0, and nextColumns q L i = r i at every i < L. The target r is a folded pair-sum word, including its center if L is odd. The result determines pair sums and output digits. Different original digit splits can have the same pair sums.

## Reconstruction

Write a(i) for carry q i and b(i) for carry q (L-i). Both start at zero. Put d(i) = 1 exactly where q(i) and r(i) both equal 9, and d(i) = 0 elsewhere. [NineCode](NineCode.lean.in) proves, modulo two,

    a(i+1) = b(i) + d(i)
    b(i+1) = a(i) + r(i).

For p equal to 0 or 1, M(p,j) adds d(i) at indices i < j with i mod 2 = p and r(i) at the remaining indices i < j. The endpoint mass_trace identifies M(p,j) mod 2 with b(j) when j mod 2 = p, and with a(j) otherwise. This is an equality for the actual carries at every cut. The actual pair equation next_column_no_overflow then recovers every q(i). Theorem complete_recovery compares the entire physical width, both carries including the endpoints, and every emitted digit. It only compares d on i < floor(L/2).

Let k = floor(L/2). Even width forces M(0,k) and M(1,k) to have the same parity because the carries meet. Odd width forces M(p,k) mod 2 to equal floor(r(k)/2) mod 2 for the parity p opposite to k mod 2. Here q(k) has to be even, including when L = 1. [Deletion](Deletion.lean.in) uses these identities to prove omit_one. One may omit the mark at any chosen j < k in even width, or at any j < k of opposite parity to k in odd width. All remaining comparisons are restricted to positions where r(i) = 9. In particular, single_nine gives uniqueness for a single such 9. The separate forced_unmarked endpoint forces d(i) = 0 at each cut where the two partial sums have the same parity.

The earlier [nongrowing ambiguity work](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8130019799) treats local transitions and prefixes avoiding 9. The [0/11 result](https://github.com/taco-jpg/p196-algorithm/commit/6f1f09910515d74116577088beb8ae2c4bbd231b) treats a special target. This packet permits arbitrary target symbols and repeated nines, and uses the complete terminal condition. Neither a growing parent nor entry from the orbit of 196 follows.

## Verification

Source base 24312e308a8bac32b6d3105f1531c98e688690c3. The sole main import is P196.Foundations.LychrelDigitSums, Git blob 8a865176625283648a8a20dd2411ed77670eb0a2, SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57. Its reused object SHA256 is a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4. Each module was compiled strictly in one Lean thread, replayed using the official lean4checker at e11f65c651edd58d68ba260015d2bfde5102cd7f, and audited through a fresh import. All nine initial theorem signatures and axiom declarations are in [NineCode audit](logs/NineCode/audit.log) and [Deletion audit](logs/Deletion/audit.log). All nine use only propext, Classical.choice and Quot.sound. Each log records the command, source and object hashes, timing and exit. Compressed files preserve the same replayed objects and preceding failed attempts, including a missing provider path on the initial import.

The snapshots have an extra .in suffix so the default build is unchanged. Run `bash research/checkpoints/nongrowing-nine-code/reproduce.sh /absolute/path/to/provider-root` with lean and lean4checker in PATH. The provider root should contain P196/Foundations/LychrelDigitSums.olean. No full repository build or acceptance of a decimal certificate is claimed.

## Exactly two odd-width parents and their exclusion from 196

[OddSharp](OddSharp.lean.in) proves the odd-width exception is essential at every width 2k+1 for k at least three. Write a power of a symbol for that many repetitions. The table gives the outside-to-inside half followed by the actual center. The opposite half is its reflection.

| Row | Half | Center |
| --- | --- | --- |
| Target | 2^(k−3) 3 9 2 | 2 |
| Parent A | 1^(k−2) 9 11 | 0 |
| Parent B | 1^(k−2) 14 10 | 10 |

The only target nine in the half is at k−2, with the same parity as the center index k. The theorem odd_sharp proves that the displayed parents are distinct and exhaust every admissible nongrowing pair-word parent. It keeps the full interval of carry cuts. It makes no assertion about possible shorter, growing parents.

[OddOrbit](OddOrbit.lean.in) proves each parent has an ordinary positive realization. Every such realization has a nonpalindromic first step, then reaches the palindrome 2^(k−3) 3922293 2^(k−3). For k = 3 this reads 3922293 with empty padding. The value modulo eleven is 3 for even k and 1 for odd k. The wrapping lemma wrap_mod11 proves that adding a copy of digit a at each end of an odd-width word of residue h changes its residue to 2a−h modulo eleven. The general eventual-divisibility theorem in Foundation excludes this palindrome from every positive orbit at time six or later. The earlier checked 196 prefix excludes the initial times. Consequently no_actual_palValue, no_actual_target and no_actual_parent exclude the palindrome, the complete target pair sums, and each of the two complete parent pair-sum rows at every time on the literal orbit of 196. No first-hit assumption is used.

The [three sharpness endpoints](logs/OddSharp/audit.log) and [nine arithmetic and orbit endpoints](logs/OddOrbit/audit.log) passed the same three verification steps. In OddOrbit, wrap_mod11 and palValue_mod11 use only propext and Quot.sound. See the logs for the exact per-theorem lists.

## Constructive finite inverse and width entries

The four additional modules are strict Lean 4.19.0 results with same-object kernel replay and imported type and axiom checks. These 22 public theorem endpoints bring the packet to 43. The first decoder attempt in [attempts/decoder01](attempts/decoder01) remains an inactive historical draft. Use the files in this directory for the checked version.

[RecoverBit](RecoverBit.lean.in) enumerates subsets of the physical target nines except a chosen site j. Here j may equal the number of pairs for no deletion. The function recoveredBit fills that site from the terminal parity equation. The theorem restore_exact proves the restored marks agree with the original parent's marks throughout the half-word.

[Decoder](Decoder.lean.in) computes both cuts from the parity masses. With t the distance to the nearer end, the pair formula uses the exact equation

    2 q(t) + a(t) + b(t+1) = r(t) + 10 (a(t+1) + b(t)).

At an odd center q(t) equals r(t)/2 + 10 b(t) − a(t). The total function check verifies the reconstructed admissible row, all its columns, center and real final carry. The theorem inverse_iff quantifies only over a finite list of accepted masks for a specified target. The list has at most 2^h elements, with h the number of non-omitted nines in the half. This is an upper bound and allows repetitions.

[Physical](Physical.lean.in) gives realized_iff and inverse_physical for genuine positive integer inputs with both widths equal to L and the prescribed complete successor pair-sum word. The latter permits any splitting into successor digits. Theorem orbit_masks shows the particular mask for an ordinary orbit edge agrees with the supplied input's original pair sums, emitted digits and all physical carries.

[Entries](Entries.lean.in) imports [the checked EntryWindow supplier](https://github.com/taco-jpg/p196-algorithm/tree/fd858db6bb1e09275652fbd5d8eac1a529422160/research/checkpoints/direct196-global-overflow-carry) from #511. The list pool automatically selects a legal omission. Every listed word is a physical parent and every physical parent has a representative with the same full carry trace. The theorem before_gate_finite removes the missing pool premise of the original before_gate_cover.

For any target r, entries L k r recursively includes r itself and descends through pool at most k times. Theorem window_finite proves the original Window predicate equivalent to a successful Gate on this explicit list. Theorem band_finite covers arbitrary k at positive width with a single shortlist of depth 4 − lowerPotential(r(0)). The equivalence includes all ordinary intervening widths. The growth Gate is the original directed path proposition. This calculation eliminates the infinite row quantifiers in the nongrowing part. It retains the original Gate test and permits an arbitrary positive input at the previous width. No reachability from 196 or all-time avoidance follows by itself.

### Replay of the extension

Use [reproduce.sh](reproduce.sh) with a provider root containing the original P196/Foundations, P196/Agent101DigitSplit, P196/Agent105InverseBoundaries and P196/Direct196Overflow project object directories. Use the provider modules in [providers.json](providers.json), which lists source and object SHA-256 hashes. Agent101 and Agent105 are from base 24312e308a8bac32b6d3105f1531c98e688690c3. Direct196Overflow comes from #511 at fd858db6bb1e09275652fbd5d8eac1a529422160 with [InteriorTrace from #524](https://github.com/taco-jpg/p196-algorithm/tree/335cffd3d30bc9285684c576775276b1119fe8da/research/checkpoints). The original NineCode and Deletion objects match those imported by EntryWindow. No upstream theorem was ported or rechecked. This is an isolated checkpoint and is outside the active build.

| Module | Strict compile | Kernel replay | Imported audit | Endpoints |
| --- | ---: | ---: | ---: | ---: |
| [RecoverBit](logs/RecoverBit) | 2.75643 s | 1.49626 s | 0.45186 s | 4 |
| [Decoder](logs/Decoder) | 1.90449 s | 1.36348 s | 0.48809 s | 7 |
| [Physical](logs/Physical) | 1.11105 s | 0.44437 s | 0.48949 s | 3 |
| [Entries](logs/Entries) | 0.94549 s | 0.58443 s | 0.90222 s | 8 |

Each module includes the original .lean.in source, matching imported audit, compressed .olean, and the three command logs with exact hashes. All endpoints use subsets of propext, Classical.choice and Quot.sound. The imported audit lists the actual set per endpoint. RecoverBit's attempt archive preserves the timed-out run, a dependent rewrite failure and the compile-only interruption before replay. Decoder's archive preserves the original two arithmetic proof failures. The final arithmetic equalities use separate lemmas with explicit numeric arguments.

## Later exact depth-schedule archive

The [literal depth-schedule note](DEPTH.md) and its accompanying source, provider, object and attempt records are retained from original commit `f1b4a71199e0b129f55063ba8f2d27b4df8ba6d6`. The reported six-module/fifty-nine-audit historical scope stays separate from the still-open safety-language target and its depth-zero counterexample. The preceding README remains unchanged. Both the replaced GrowthList compile log and its [earlier version](logs/GrowthList/compile.main-150879ad.log) are preserved; their original source/runtime identities do not establish a new canonical run.
