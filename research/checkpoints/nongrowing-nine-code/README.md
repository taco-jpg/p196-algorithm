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
