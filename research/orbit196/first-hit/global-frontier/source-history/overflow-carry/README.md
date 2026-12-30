> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/direct196-global-overflow-carry/README.md).

# Decimal 196 and an overflow first hit with a nongrowing parent

**The original conjecture is open.** This inactive checkpoint starts with two checked modules rooted at main `24312e308a8bac32b6d3105f1531c98e688690c3`. Both modules use the namespace `P196.Direct196Overflow.CarryPartition`. They address the common unbounded interior of the A and B branches of `Direct196Nongrowth.FirstHitReduction` at that main revision. They retain a given canonical pair, without any independent choice of its interior coefficients. They do not eliminate an entire branch.

## Scope and proof

Take any t≥1. Supply canonical p,d for the literal orbit of 196 at times t−1,t with the same width L. Assume zero final carry at t−1, final carry one at t, and a palindrome at t+1. No earlier-avoidance premise is needed. The accepted first-hit alternatives supply exactly these data for an overflow hit after time 110.

* [CarryPartition](P196/Direct196Overflow/CarryPartition.lean.txt), `actual196_profile`, uses the existing canonical step and overflow palindrome equivalence. Put q = columnSum p L. For every physical i, d(i) is output q i, and the mirrored sum at time t is 0 or 11.
* `column` shows that the old low carry c, padded by zero beyond width, satisfies d(i)+c(i+2) = d(L−1−i)+c(i). The new sum is 11 exactly when c(i) ≠ c(i+2). The old carries forbid 101 at consecutive positions. In the proof, the two outgoing carries agree by the bounds on digits and the 0/11 alternatives. Applying that equality to the next column converts the input at the reflected digit into c(i+2). This includes the final physical column and uses no unconstrained tail.
* `head_boundary` gives d(0)=5 and d(L−1)=6. `orientation` in [StrideCounts](P196/Direct196Overflow/StrideCounts.lean.txt) forces a digit 5 on a rise of c over two positions, a 6 on a fall and a zero elsewhere.
* `interval_balance` is the exact telescoping count on every stride-two interval. `parity_partition` implies equally many 5s and 6s in each parity class separately, hence an even number of 11s in each. `unique_parent` shows that knowing the entire binary pattern fixes all intervening digits and old pair sums and carries. It does not determine the digit split of p or assert existence.

## Evidence and reuse

For Extensions 1 through 6 the only external project import is `P196.Foundations.LychrelDigitSums`. The original source SHA256 is `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`, [original object](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/63f80c5d3211e3835241337b7622593246519fb3) SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. [Inherited receipt](../../../../../digit-carry/nongrowth/two-step-criterion/foundation_reuse.json). No provider process ran. The checker is leanprover/lean4checker v4.19.0 at `e11f65c651edd58d68ba260015d2bfde5102cd7f`, using default same-object replay. Every imported audit repeats the literal types with all arguments. Only propext, Classical.choice and Quot.sound appear.

| Module | First revision | Accepted compile, replay and audit in seconds | Endpoints |
|---|---|---|---|
| CarryPartition | [failed](logs/CarryPartition-01/compile.log) | [2.314, 1.406, 0.754](logs/CarryPartition-02) | [5](logs/CarryPartition-02/audit.log) |
| StrideCounts | [failed](logs/StrideCounts-01/compile.log) | [4.679, 2.076, 1.191](logs/StrideCounts-02) | [4](logs/StrideCounts-02/audit.log) |

Each logs folder contains the actual commands, absolute environment and exit codes, original logs, checked source snapshots and object hashes. Empty native stdout is intentional. Source and audit files are stored with an additional .txt extension. In a fresh isolated root, remove that extension on the selected Lean copies and supply the above Foundation object in its module path. Set LEAN_PATH to the isolated root. The commands for each new module in dependency order are recorded in compile.json, replay.json and audit.json. The runner is [preserved](gate.py.txt). Compressed accepted objects are provided under P196/Direct196Overflow so consumers can reuse them directly. No main build, registration, official catalog integration or independent review is claimed.

## Extension 2. An exact measurable obstruction at time t

[CanonicalGap](P196/Direct196Overflow/CanonicalGap.lean.txt) consumes the checked CarryPartition object unchanged. Remove the outer two zero ports on each end and read c(2),...,c(L−1) as decimal digits, units first. Call the resulting ordinary value C. The theorem `binary_quotient` proves that C has exactly L−2 digits, is a positive palindrome, and uses only zero and one. Reflection follows by induction from the previously checked column identity.

In `exact_gap`, for n = value d L, summing that identity against powers of ten yields

    n = reverse10 n + 99 C.

Indeed the two port sums have values 100 C and C because the two extreme ports on both ends vanish. At even L, C has even width, hence 11 divides C. The Foundation result `AstraModular.even_width_palindromic_overflow_dvd121` already gives 121 dividing **step n**. Combining sum and difference gives `actual196_even_obstruction` directly on the preceding **n = orbit 196 t**. Both n and its reversal must be divisible by 121, while their difference is divisible by 1089. This applies to the same p,d hypotheses as before plus even L. No divisibility by 121 for all actual orbit values is asserted.

[Original compile, replay, imported audit, all logs and hashes](logs/CanonicalGap-01) passed in 7.735, 3.311 and 1.190 seconds respectively on the first attempt. All three endpoints use only the standard three axioms. No prior target was rebuilt or replayed.

## Extension 3. Two forbidden carry states in a still earlier growing row

[GrowingProfilePorts](P196/Direct196Overflow/GrowingProfilePorts.lean.txt) works on an arbitrary admissible r of width W growing to the same q of width W+1 in Profile q d (W+1). At any physical cut j, take a = carry r j, c = carry r (W−j), s = extended r W (W−j), and the two ports u,v of q at j and j+1.

* `no_upper_nine_state` excludes (a,c,s,u,v) = (1,0,9,1,1) at all cuts. The local law forces the identical state immediately to the left. Finite induction reaches a contradictory initial carry.
* `no_lower_zero_state` excludes (0,1,0,0,0). The left adjacent column would emit a low 9, incompatible with the allowed parent coefficients implied by the two zero ports. The first cut has a nonzero initial delay.

All three new endpoints passed [compile, default replay, full imported audit](logs/GrowingProfilePorts-01) in 6.686, 4.681 and 1.782 seconds. The initial [EvenGrowingCenter application](logs/EvenGrowingCenter-01) returned −9 at 176.149 seconds with empty stdout and no object. Its first attempt is included solely as a failed revision. No cause for the termination is inferred.

## Extension 4. The growing predecessor of an even-width terminal row

[EvenGrowingCenter](P196/Direct196Overflow/EvenGrowingCenter.lean.txt) and [EvenCenterOrbit](P196/Direct196Overflow/EvenCenterOrbit.lean.txt) prove a restriction at every width. Given t≥2, supply the actual canonical u,p,d at t−2,t−1,t of widths 2k+1, 2k+2, 2k+2. Assume the final addition overflows and reaches a palindrome. All earlier modes follow from those literal widths. The theorem `actual196_even_center` retains the complete growing map into q = columnSum p (2k+2) and the 121 divisibility at t. Exactly the following necessary alternatives remain, with indices counted from the units digit.

| d(k), d(k+1) | Parent coefficients |
|---|---|
| 0,0 | q(k) = 0 or 9 |
| 6,5 | q(k−1) = 10 and q(k) = 5 |

In particular the orientation 5,6 and the alternative q(k−1),q(k)=15,5 are both excluded. This applies to both A and B with the indicated earlier widths. The unrefined same-width older case is separate. The two central ports agree by the checked binary quotient symmetry. The older center has an even coefficient and shares the adjacent reflected digit. The two excluded configurations give exactly the two impossible states in Extension 3.

The [first attempt](logs/EvenGrowingCenter-01) was killed, and the [second](logs/EvenGrowingCenter-02) failed on two arithmetic implications missing the old emitted-digit bound. Both exact failures are preserved. The explicit output bounds and an arithmetic split were then added. [Four endpoints](logs/EvenGrowingCenter-03) passed strict compile, same-object replay and imported audit in 24.959, 16.225 and 2.553 seconds. [Two ordinary endpoints](logs/EvenCenterOrbit-01) passed in 13.259, 4.661 and 20.764 seconds. All six use only the three standard axioms. No old proof was rerun.

## Extension 5. Transport across an arbitrary run of nines

In [NineTransport](P196/Direct196Overflow/NineTransport.lean.txt) define F(i) = s(i) + a(i) + 10 c(i) for the older growing row, using the same delay, low carry and reflected carry as Extension 3. At each physical cut, `flux_balance` gives

    F(i) + F(i+1) = q(i) + 11 (a(i+1) + c(i+1)).

In particular, `flux_nines` proves the alternating mod-11 relation for every length run of 9s. The theorem `run_from_ones` finds the actual left opening 5,15 followed by a possibly empty run of 9s before any adjacent pair of upper ports. At such an opening i, `five_fifteen_flux` restricts F(i) to 0 or 6, with exact carry and delay constraints in the latter branch. The [first attempt](logs/NineTransport-01) is retained. [Four public endpoints](logs/NineTransport-02) passed compilation, replay and full imported audit in 32.906, 9.744 and 676.756 seconds, with only propext, Classical.choice and Quot.sound. Object SHA256 `f98dcb3e6a32b7e60c2624e3ec3fb99daa57040b7e9efb6c901dde8a048d45bd`.

## Extension 6. A central nine determines an older 4 or 14

[NineCenter](P196/Direct196Overflow/NineCenter.lean.txt) gives `actual196_nine_center` under the exact ordinary hypotheses of Extension 4 and q(k)=9. Use r for the mirrored sums at t−2. For some positive i with i+2≤k, **the same rows** satisfy

    q(i−1), q(i), q(i+1) = 5, 5, 15
    r(i−1), r(i), r(i+1) = 15, 9, 5
    q(j) = 9 for i+2 ≤ j < k.

At i the older state is (a,c,s)=(1,0,5). Put m=k−i−2. This counts nines strictly between the 15 and the lower center. When m is even, r(k)=4, c(k)=0 and F(k)=5. When m is odd, r(k)=14, c(k)=1 and F(k)=15. The proof combines the two openings in Extension 5 with F(k)+r(k)=9+20 c(k) and even r(k). It eliminates the F(i)=0 opening and uses the required preceding column on the other opening. [All three public endpoints](logs/NineCenter-01) passed on the first attempt in 388.017, 16.565 and 1.120 seconds.

## Extension 7. Recovering the old center from any growing target

[CenterDecoder](P196/Direct196Overflow/CenterDecoder.lean.txt) additionally imports the original [InteriorTrace from PR 524](https://github.com/taco-jpg/p196-algorithm/tree/335cffd3d30bc9285684c576775276b1119fe8da/research/checkpoints), [xz object](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/644edcb00676808da1aa304f0879690116886ccd), uncompressed SHA256 `944888b14eb90d02b7ecac69337ee744aeec8e479b97ab5f3f4b8e1a935a8033`. This reuses the checked `Interior.growing_edge`. Stage CarryPartition before InteriorTrace. There is no dependency on a later palindrome or a shared outer state in the new theorem statements.

Read any target q from the units end. Start f(0)=0, then set f(i+1)=(q(i)+11−f(i)) mod 11. For every complete admissible growing predecessor of width W, `residual_eq` proves f(i)=F(i) mod 11 up to and including i=W. If W=2k+1, let H be f(k) if its parity matches q(k), and f(k)+11 otherwise. The theorem `center_decoder` proves

    F(k) = H
    r(k) = (q(k)+20−H) mod 20
    carry r (k+1) = 1 if q(k)<H and 0 otherwise.

Thus all admissible growing parents of the same target have the same central coefficient and outgoing carry. In particular f(k)=10 with q(k) odd excludes **every** such parent by `forbidden_center_residue`. The test is necessary only. No claim of full inverse existence is made. [All four public endpoints](logs/CenterDecoder-01) passed on the first attempt in 6.977, 3.108 and 1.042 seconds. A voluntary workspace flock serialized the new module gate. The seven audited endpoints of Extensions 6 and 7 use only propext, Classical.choice and Quot.sound.

## Extension 8. Single-cut feasibility for arbitrary growing images

[ScalarLift](P196/Direct196Overflow/ScalarLift.lean.txt) reuses the exact CenterDecoder and InteriorTrace objects. Let v=q(i), f=f(i) from Extension 7. A scalar lift F satisfies F mod 11 = f and F=s+a+10 c for a delay s and carry bits a,c, with s and v−s both decimal digits. The theorem `actual_scalar_lift` gives this necessary property of every physical growing image at every i<W. The numerical predicate is fully classified by `possible_lifts` and `ten_lift_iff`.

| Residue | Weighted value F | Necessary and sufficient for scalar feasibility |
|---|---|---|
| f<10 | f | f≤v+1 and v≤f+9 |
| f<10 | f+11 | f≤v≤f+10 and v≤18 |
| f=10 | 10 | v≤18 |

No other lift occurs. `growing_cut_test` gives a target-only exclusion and the exact forced weighted value on either outer fringe. Neighboring transitions and center closure are separate requirements for a physical inverse.

The [first attempt](logs/ScalarLift-01) omitted v≤18 in the reverse implication for the upper lift. With f=9, v=19 satisfies the other proposed inequalities but cannot be a sum of two decimal digits. The [corrected six endpoints](logs/ScalarLift-02) passed strict compilation, default same-object replay and full literal imported audit in 4.392, 2.550 and 0.998 seconds using only propext, Classical.choice and Quot.sound. The gate used the same single-module workspace lock and pinned Lean 4.19.0. No older object was rebuilt.

## Extension 9. Every disagreement is exactly nine

[GrowingAmbiguity](P196/Direct196Overflow/GrowingAmbiguity.lean.txt) applies at **every** offset i<W and for both source width parities. Take any two admissible, complete growing images r→q and p→q. Theorem `growing_disagreement` proves that r(i)≠p(i) implies both of the adjacent residuals f(i), f(i+1) differ from 10 and

* r(i) = p(i)+9 with the reflected carries respectively 1 and 0, or
* p(i) = r(i)+9 with the reflected carries respectively 1 and 0 in that order.

In `ten_iff_mismatch`, f(i+1)=10 detects precisely when the outgoing low carry differs from the incoming reflected carry. This forces r(i)=9. When only f(i)=10, `growing_coefficient` forces r(i)=q(i)+10 below 9 and r(i)+10=q(i) above 9. When both residues avoid 10 that theorem gives the exact equation r(i)+f(i)=q(i)+9 c(i). These statements use the entire actual growing image and do not require a common outer state.

The [first proof attempt](logs/GrowingAmbiguity-01) left the output as an unfolded modular term in one hypothesis. [Specifying the same emitted digit explicitly](logs/GrowingAmbiguity-02) closed all four new endpoints in 13.387, 5.251 and 0.775 seconds. `image_law` uses only propext and Quot.sound. The other three use those and Classical.choice. Only the new module went through the shared verification queue.

## Extension 10. An exact scan with twelve states

[SignedDelay](P196/Direct196Overflow/SignedDelay.lean.txt) retains the sign information lost by the mod-11 residue. Start T(0)=1. At each i<W, compute U(i)=q(i)+2−T(i) and obtain T(i+1) by interchanging 0 with 11 in U(i), fixing the other values. Define D(i)=min(9,max(U(i)−1,0)). These inputs and outputs are evaluated from q alone.

For each whole growing image r→q, `full_scan_eq` proves T(i)=s(i)+a(i)+1−c(i) including both extreme cuts. The theorem `reduced_decode` gives 0≤U(i)≤11 without truncation in its defining subtraction. It proves

    r(i) = D(i) + 9 a(i+1).

For U(i)=0, (a(i+1),c(i))=(1,0). For U(i)=11 the pair is (0,1). Otherwise a(i+1)=c(i). The identity `growing_carry_difference` proves that two parents agree at position i exactly when their outgoing low carries agree. This includes arbitrarily long runs of residual 10. The span of candidate coefficients is now given by a single deterministic word D. Existence of a physically realizable bit choice still requires a converse.

[All three endpoints](logs/SignedDelay-01) passed in 43.270, 9.994 and 1.657 seconds on the first attempt. Only propext, Classical.choice and Quot.sound occur. The object was staged directly on the checked GrowingAmbiguity import.

## Extension 11. Exact inverse, including sufficiency

[GrowingChoice](P196/Direct196Overflow/GrowingChoice.lean.txt) proves the converse left open in Extension 10. Given a target q of width W+1, form T,U,D as above. For a candidate bit word b(0),…,b(W), put r(i)=D(i)+9 b(i+1). Check the following finite conditions.

1. The active row r is admissible. It has positive width and head, coefficients ≤18, mirror symmetry and an even coefficient at a single center.
2. b(0)=0, b(W)=1, each b(i)≤1 and q(W)=q(0).
3. At every i<W, b(i+1) ≤ D(i)+b(i) ≤ 9+b(i+1).
4. At every i<W, T(i) ≤ q(i)+2 and U(i)≤11. The pair (b(i+1),b(W−i)) is (1,0) for U=0, (0,1) for U=11, and equal otherwise.

None of these tests computes the prior row's carries or assumes the desired image. The theorem `growing_iff_choice` proves that a completely admissible growing parent exists exactly when such a word exists. The full characterization is constructive at a given word. The theorem `choice_carries` identifies the actual carries, `growing_of_choice` proves every physical output coefficient including q(W), and `choice_of_growing` recovers each original parent at every active position. Infinite unused tails are unconstrained. This is a one-step inverse criterion, without a claim of reachability from 196. It complements the separate nongrowing work in [PR 528](https://github.com/taco-jpg/p196-algorithm/pull/528).

[The four new endpoints](logs/GrowingChoice-01) passed on the first attempt in 1.503, 0.927 and 0.642 seconds. The carry proof uses only propext and Quot.sound. The three remaining endpoints additionally use Classical.choice.

## Extension 12. Eliminate the existential bit word

[GrowingPins](P196/Direct196Overflow/GrowingPins.lean.txt) separates the numerical tests, fixed values and directed implications. [GrowingPaths](P196/Direct196Overflow/GrowingPaths.lean.txt) proves the exact graph test `growing_iff_no_conflict`.

* First check `Ready`. Require W>0, q(W)=q(0), T(i)≤q(i)+2 and U(i)≤11 for all i<W. Put j=W−1−i. When U(i) is 0 require D(j)=9. When it is 11 require D(j)=0. Otherwise require D(i)=D(j).
* Use the W+1 cuts as vertices. Pin 0 to zero and W to one. If D(0)=0 pin vertex 1 to one. At a single center i, pin i+1 to D(i) mod 2. U(i)=0 pins vertices (i+1,W−i) to (1,0) and U(i)=11 pins them to (0,1).
* Draw i+1→i when D(i)=0. Draw i→i+1 when D(i)=9. For 1≤U(i)≤10 join i+1 and W−i in both directions.
* A directed path of any length, including zero, from a fixed one to a fixed zero is a contradiction. With `Ready` and **no** such path, a growing parent always exists.

Thus the criterion inspects q and graph reachability alone. The proof uses the reflexive transitive closure of the directed edges. It does not claim a timed executable graph implementation. The theorem `extremal_parents` realizes simultaneous coordinatewise minima and maxima over all complete growing parents, even when they disagree at many cuts. For the minimum use precisely the cuts reachable from fixed ones. For the maximum use the complement of the cuts that can reach fixed zeros.

The [first draft](logs/GrowingPins-01) failed on simplification of a constant minimum, normalization of 0+1 and a substituted index in dependent elimination. The [corrected four endpoints](logs/GrowingPins-02) passed in 8.048, 2.486 and 1.013 seconds. [All five path endpoints](logs/GrowingPaths-01) passed in 1.681, 0.560 and 1.198 seconds. `route_order` uses no axioms. All other audit reports are subsets of propext, Classical.choice and Quot.sound.

## Extension 13. Ordinary growth and the three possible entry times at a hit

[GrowingOrbit](P196/Direct196Overflow/GrowingOrbit.lean.txt) reuses the original Foundation `valid_word_realizable`, `representation_next` and `lower_potential_step`. Theorem `ordinary_growth_iff` states that **a positive W-digit input with a (W+1)-digit successor having precisely the target pair sums q exists** exactly when `Ready q W` and `Consistent q W` hold. This is an equivalence on the target pair sums. It does not prescribe an individual digit splitting of the successor.

Theorem `last_growth_196` retains the supplied canonical row p at time t of the literal 196 orbit. Write L for its width, A for the lower potential of its head sum. There is a time s≤t with t−s+A≤4, with this same width throughout [s,t], such that s=0 or there is a genuine entry from L−1 digits at s−1. In the latter case the graph of the pair sums at s passes both tests, the actual earlier carries label its vertices and the earlier coefficients equal the scan output D plus nine times the outgoing carry.

Consequently `actual196_recent_entry` applies to the original hit setting of Extension 1 at t≥4. The candidate nongrowing row at t−1 has head 5 and lower potential 2. Its width L must have been reached **at one of t−3, t−2 and t−1**, with the target-only directed graph tests valid there and the exact ordinary predecessor giving the bit assignment. All rows from that entry through t are canonical rows of width L on the same orbit. The theorem neither assumes a growing edge immediately before t−1 nor excludes the possibility of this necessary history.

[All four endpoints](logs/GrowingOrbit-01) passed strict compilation, default object replay and imported audit in 1.285, 0.805 and 1.045 seconds. The first uses propext and Quot.sound. The rest additionally use Classical.choice. The interrupted queue wait had produced neither a compiler attempt directory nor an object. The guarded restart checked both before invoking the original gate.

## Extension 14. Half of the target suffices for the numerical checks

[ReflectedScan](P196/Direct196Overflow/ReflectedScan.lean.txt) shows that for a target passing Ready, T(W−i)=U(i) and U(W−1−i)=T(i+1) at every i<W. When q is symmetric of length W+1 with W>0, `ready_iff_boundary` reduces all Ready comparisons to the scan bounds and T(W)=q(0)+1.

[HalfScan](P196/Direct196Overflow/HalfScan.lean.txt) saves the remaining upper half by outward induction from the middle. Only check T(i)≤q(i)+2 and U(i)≤11 for i<W with 2i≤W. In addition require

* 2T(k)=q(k)+2 for W=2k,
* 1≤U(k)≤10 for W=2k+1.

Theorem `ready_iff_half` proves these conditions equivalent to Ready under the given symmetry and positive width. Theorem `ordinary_half_iff` transfers the result to existence of a positive W-digit input whose step has the specified pair sums. **All directed graph implications remain required**. This reduction covers numerical checks alone.

[Two reflection endpoints](logs/ReflectedScan-01) passed in 3.344, 1.755 and 0.581 seconds. [Three half-scan endpoints](logs/HalfScan-01) passed in 2.391, 1.539 and 0.464 seconds. Both first attempts passed. The two reflection identities use only propext and Quot.sound. The other proofs additionally use Classical.choice.

## Extension 15. Decide a prescribed successor, including its digit splitting

[PrefixInverse](P196/Direct196Overflow/PrefixInverse.lean.txt) changes the input from a prescribed mirrored-sum word q to a particular canonical ordinary number m with digits p of width W+1. Take q=columnSum p (W+1), and compute the reduced word D from the scan. Write S(w,i) for the sum of its first i coefficients from the units end. Then `fixed_successor_iff` proves that m has an actual positive W-digit predecessor exactly under the following conditions.

1. The leading digit p(W) is 1.
2. At every cut i≤W, S(p,i)≤S(D,i).
3. The single word b(i)=S(D,i)−S(p,i) satisfies the four numerical and bit checks in Extension 11.

The test has no freely chosen bits or existential predecessor. Theorem `prefix_balance` follows by summing the decoded coefficients and applying the checked Foundation identity `wordSum_output`. In `actual_prefix_bits`, the word b recovers the original carries and r(i)=D(i)+9 b(i+1) recovers every original source coefficient. Conversely `split_reconstruction` proves equality at every physical successor digit, including its leading digit. Positivity and ordinary realization follow by the Foundation theorem `valid_word_realizable`. This result does not by itself decide the same-width case.

[All four endpoints](logs/PrefixInverse-01) passed on the first attempt in 1.658, 0.942 and 0.979 seconds. All report only propext, Classical.choice and Quot.sound.

## Extension 16. Exact same-width inverse on a prescribed number

[GrowthFrame](P196/Direct196Overflow/GrowthFrame.lean.txt) and [PaddedStep](P196/Direct196Overflow/PaddedStep.lean.txt) reduce the same-width problem to the verified growing decoder without enumerating possible cuts or alternative splittings of the requested output. For any W-digit m with canonical digits p, form

    M = 10^(W+4) + 100 m + 10.

In units-first order the digits of M are 0,1, the W digits of m, and 0,0,1. A source row r for m extends to a symmetric row for M by adding 10,0 on its low end and 0,10 on its high end. Theorem `frame_value` proves the precise numerical identity. The padded source has width W+4 and the padded output has width W+5.

Theorem `flat_successor_iff` says m has a positive W-digit predecessor iff the Extension 15 test passes on M and the recovered coefficient at index 2 is positive. The two outer recovered coefficients are 10 and 0 automatically by `padded_head`. Removing the two pairs leaves a valid active width-W row with nonzero head. Theorems `flat_exact` and `flat_valid` recover this same row in both directions. The positive head is part of the criterion. These results fix the entire numeral m, whereas the separate work on same-width mirrored-sum targets allows distinct digit splittings.

The [original attempt](logs/GrowthFrame-01) left a shifted lambda unreduced in the reflection step. The [corrected four endpoints](logs/GrowthFrame-02) passed in 5.960, 1.890 and 0.434 seconds. The [successor module's six endpoints](logs/PaddedStep-01) passed on the first attempt in 1.683, 0.424 and 1.487 seconds. The audit reports only subsets of propext, Classical.choice and Quot.sound.

## Extension 17. One history test for the three entry times

[PhysicalHistory](P196/Direct196Overflow/PhysicalHistory.lean.txt) combines the preceding results. In `any_parent_iff`, a positive canonical numeral m of width L with digits p has an ordinary positive predecessor iff `FlatTest p L` or `SplitTest p (L−1)` holds. No third width is possible.

For the stronger test, write Gate(z,L) for the directed path and arithmetic criterion applied to a possible width-L pair-sum word z arriving from L−1. Put r = flatRecovered p L. The theorem `visit_iff` proves the following equivalence.

* Some ordinary positive (L−1)-digit input grows to width L, then reaches the **prescribed numeral m** after zero, one or two additional width-preserving steps.
* Either SplitTest p (L−1) holds, or FlatTest p L holds together with at least one of the two conditions below.
  * Gate(r,L) holds.
  * A complete admissible nongrowing pair-sum parent z of r exists, and Gate(z,L) holds.

This is an exact test of the indicated finite history with arbitrary positive start. Only the final route retains an existential parent on pair sums. It is neither a claim of uniqueness nor a determination that the start lies on the 196 orbit.

[VisitOrbit](P196/Direct196Overflow/VisitOrbit.lean.txt) supplies `actual196_history`. At t≥4, take actual canonical p,d at t−1,t of common width L with carries 0,1 and a palindrome at t+1. The same prescribed p must pass the history test. This simultaneously treats all three locations of the entry from Extension 13. For the last route `before_gate_cover` allows one representative per non-omitted mark pattern at the nines of r, provided the pool covers every actual parent. If all lower-half nines are confined to a single allowed position, `before_gate_one` and `actual196_last_gate` reduce the last route to the graph test of **one** supplied parent. In odd width the omitted position must have parity opposite to floor(L/2).

The import from [PR 528 at 9ceb174a](https://github.com/taco-jpg/p196-algorithm/tree/9ceb174a502dc35546fc3b1d05a4fe9693d73590/research/checkpoints/nongrowing-nine-code) uses the exact [NineCode](https://github.com/taco-jpg/p196-algorithm/blob/9ceb174a502dc35546fc3b1d05a4fe9693d73590/research/checkpoints/nongrowing-nine-code/logs/NineCode/replay.log) object `e125f349f321a3908bcecd980bbf23156c955b1c770d8a8f79f4733fd8c2713c` and [Deletion](https://github.com/taco-jpg/p196-algorithm/blob/9ceb174a502dc35546fc3b1d05a4fe9693d73590/research/checkpoints/nongrowing-nine-code/logs/Deletion/replay.log) object `94e0486a6125af346ad54571a2f4c895838eae80df7048a666d74ddac8fd115d` in P196/Direct196Inverse. Both were verified against those earlier receipts and reused without rebuilding or replaying. The two imported theorems are `omit_one` and `single_nine`.

[Five physical-history endpoints](logs/PhysicalHistory-01) passed in 0.498, 0.322 and 0.771 seconds. [Five orbit and reduction endpoints](logs/VisitOrbit-01) passed in 0.580, 0.361 and 0.917 seconds. All succeeded on the first attempt and use only propext, Classical.choice and Quot.sound.

## Extension 18. All-age obstruction on the terminal numeral

[EntryWindow](P196/Direct196Overflow/EntryWindow.lean.txt) defines Window(L,k,q) recursively. At k=0 test Gate(q,L). At k+1 allow Gate(q,L) or a complete nongrowing parent r of q satisfying Window(L,k,r). Theorem `window_iff_band` is exact for positive L. It asks whether the word q can occur at width L after entering from width L−1 and then taking at most k same-width steps. All intervening widths are required in the ordinary realization. No fixed seed is assumed.

For the original lower potential P of the outer sum, `window_shorten` reduces **any** accepted k to 4−P(q(0)). Theorem `mature_target` proves the corresponding test is necessary for every observation of q at time t from any positive seed with t+P(q(0))>4.

[ProfileOccurrence](P196/Direct196Overflow/ProfileOccurrence.lean.txt) takes a complete Profile q d L, without a specified earlier digit splitting. The number v=value d L is nonpalindromic and its next iterate is a palindrome. Since v has leading digit six, every direct predecessor must have the same width. Theorem `prior_forced` uses the original `ReverseAddInverse.symmetric_value_injective` to force all prior mirrored sums to equal q and the predecessor to be nonpalindromic.

Since q(0)=5, the window bound is two. If Window(L,2,q) fails, `profile_occurrence_window` excludes **the number v itself** at every time t≥4 on every positive orbit. In particular `profile_excluded_196` excludes it at every age on the 196 orbit for L≥6 by the accepted earlier width bound. Conversely, `profile_realization` shows every accepted window gives an actual positive history with the required width increase, the prescribed q and v, two nonpalindromic final inputs and then a palindrome. Earlier avoidance before those two inputs and reachability from 196 are not asserted.

[Five entry-window endpoints](logs/EntryWindow-01) passed in 1.103, 1.822 and 0.943 seconds. [Five profile endpoints](logs/ProfileOccurrence-01) passed in 1.555, 0.752 and 0.914 seconds. Both attempts were first passes, with only subsets of the standard three axioms.

## Extension 19. Exact variable-seed characterization by units digit

[BlockedProfile](P196/Direct196Overflow/BlockedProfile.lean.txt) strengthens the preceding time restriction. Theorem `blocked_ancestry` forces every earlier row of a blocked word to have the same width, with a lower potential sufficient to pay for every intervening clock. This gives `blocked_all_times` and `blocked_196`. If Window(L,2,q) fails for a Profile q d L, **the number v=value d L cannot occur anywhere on the 196 orbit, at any age and any width**. The same holds for every positive seed with units digit at least six.

[UnitChoice](P196/Direct196Overflow/UnitChoice.lean.txt) proves a converse construction. Changing the two exterior digits while preserving their sum preserves the entire next iterate. Entry into width L followed by a same-width segment ending at outer sum five requires an entry source with outer sum between 10 and 14 inclusive. The previous width is at least two for a Profile.

[SeedWindow](P196/Direct196Overflow/SeedWindow.lean.txt), `seed_units_iff`, fixes the complete target v and a units digit k≤9. There is a positive starting integer with units digit k that reaches v at a strictly positive time **if and only if** k≤4 or Window(L,2,q) holds. Every digit 0 through 4 admits an input of width L reaching v in one step. A passing window supplies every digit 5 through 9 on a width L−1 input reaching v in two through four steps. Thus `shorten_seed` compresses any positive observation to at most four steps while retaining the seed's units digit and the full target. The starting integer can change.

This is an exact limit on exclusions that only use the initial units digit. In particular a passing test supplies a short history from some seed ending in 6. It does not prove a history from 196 or exclude earlier palindromes before the terminal two inputs.

All three modules passed on their first attempts. Times in seconds for strict compilation, same-object replay and imported-type audit were 2.680, 0.844, 0.850 for [three blocked endpoints](logs/BlockedProfile-01), 1.854, 0.846, 0.715 for [three units endpoints](logs/UnitChoice-01), and 2.086, 0.814, 0.992 for [five seed endpoints](logs/SeedWindow-01). All endpoint dependencies are subsets of propext, Classical.choice and Quot.sound.

## Stop checkpoint for native continuation

Research on this branch stopped at owner request. The previous complete object-backed checkpoint is [12bf162e](https://github.com/taco-jpg/p196-algorithm/tree/12bf162e22b5e1416d13af92167fc5c707f926b0/research/checkpoints/direct196-global-overflow-carry), with 28 checked modules and 112 audited endpoints. The two additional source and audit pairs below completed the local gates before the stop. Their gate console output and object hashes are preserved in [stop-evidence](stop-evidence). Original objects, timing JSON and full raw logs remain only in the isolated host checkout. There was no post-stop rebuild, object packaging, or remote recheck.

* [InnerChoice](P196/Direct196Overflow/InnerChoice.lean.txt), `vary_second`, proves a nonpalindromic splitting at width at least four if the two outer digits differ or the second mirrored sum is strictly between 0 and 18. Both the initial units digit and the entire next integer are preserved.
* [ClearBand](P196/Direct196Overflow/ClearBand.lean.txt), `clear_band`, proves that every integer in the same-width interval ending at a Profile's prior word q is nonpalindromic, subject to the explicit canonical interval and j≤2. The initial two sums are respectively (5,10 or 15), (2,15 or 17), or (1,7 or 8) for j=0,1,2. The initial unsuccessful console diagnostics are separate in stop-evidence. The failed source remains in the host attempt directory.

### Native handoff

The Serotine research claim `p196-growth-target-residual-scalar-lifts-interior-delay-compatibility-only` reached the mathematical checkpoint 41d25e77 before the all-time extensions. The interrupted private session could not be recovered after the reboot. No duplicate agent was registered. The later lane and ownership context are in [the stable #505 entry](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173416630). All local processes in this lane have exited. This work is paused with no automatic continuation.

Two **uncompiled drafts** are saved under [pending-stop](pending-stop), separately from checked sources and outside the main build. First resolve `EntrySplit.lean.txt`, including whether a growing input and the checked two-column data exclude the j=1 interval. Then resolve `StrictWindow.lean.txt`, which proposes first-palindrome histories with initial units held fixed and the precise exceptional digit/width condition retained. Neither draft has any verification claim. They may require corrections. The ordinary 196 starting value remains fixed in the open conjecture. Rechoosing an arbitrary seed ending in 6 cannot settle it.

Preserve existing dependencies, attempts and successful objects. The latest two object files have the SHA256 values in stop-evidence. Use the original files in `/workspace/scratch/2887b1584c99/decimal-wholehit/.whole` if available, including logs/InnerChoice-01, logs/ClearBand-01 and logs/ClearBand-02. No main integration, catalog update or independent review was performed at the stop. P196 remains open.
