# Decimal 196 and an overflow first hit with a nongrowing parent

**The original conjecture is open.** This is a checked, inactive, two-module checkpoint rooted at main `24312e308a8bac32b6d3105f1531c98e688690c3`. Both modules use the namespace `P196.Direct196Overflow.CarryPartition`. They address the common unbounded interior of the A and B branches of `Direct196Nongrowth.FirstHitReduction` at that main revision. They retain a given canonical pair, without any independent choice of its interior coefficients. They do not eliminate an entire branch.

## Scope and proof

Take any t≥1. Supply canonical p,d for the literal orbit of 196 at times t−1,t with the same width L. Assume zero final carry at t−1, final carry one at t, and a palindrome at t+1. No earlier-avoidance premise is needed. The accepted first-hit alternatives supply exactly these data for an overflow hit after time 110.

* [CarryPartition](P196/Direct196Overflow/CarryPartition.lean.txt), `actual196_profile`, uses the existing canonical step and overflow palindrome equivalence. Put q = columnSum p L. For every physical i, d(i) is output q i, and the mirrored sum at time t is 0 or 11.
* `column` shows that the old low carry c, padded by zero beyond width, satisfies d(i)+c(i+2) = d(L−1−i)+c(i). The new sum is 11 exactly when c(i) ≠ c(i+2). The old carries forbid 101 at consecutive positions. In the proof, the two outgoing carries agree by the bounds on digits and the 0/11 alternatives. Applying that equality to the next column converts the input at the reflected digit into c(i+2). This includes the final physical column and uses no unconstrained tail.
* `head_boundary` gives d(0)=5 and d(L−1)=6. `orientation` in [StrideCounts](P196/Direct196Overflow/StrideCounts.lean.txt) forces a digit 5 on a rise of c over two positions, a 6 on a fall and a zero elsewhere.
* `interval_balance` is the exact telescoping count on every stride-two interval. `parity_partition` implies equally many 5s and 6s in each parity class separately, hence an even number of 11s in each. `unique_parent` shows that knowing the entire binary pattern fixes all intervening digits and old pair sums and carries. It does not determine the digit split of p or assert existence.

## Evidence and reuse

The only external project import is `P196.Foundations.LychrelDigitSums`. The original source SHA256 is `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`, [original object](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/63f80c5d3211e3835241337b7622593246519fb3) SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. [Inherited receipt](../serotine1-nongrowth/foundation_reuse.json). No provider process ran. The checker is leanprover/lean4checker v4.19.0 at `e11f65c651edd58d68ba260015d2bfde5102cd7f`, using default same-object replay. Every imported audit repeats the literal types with all arguments. Only propext, Classical.choice and Quot.sound appear.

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

## Extension 5. Pending central-nine proof

The current accepted scope remains the preceding six modules. [NineTransport](P196/Direct196Overflow/NineTransport.lean.txt) is awaiting the full imported audit and command receipts. [NineCenter](P196/Direct196Overflow/NineCenter.lean.txt) is an uncompiled successor draft. Both remain outside the active build. The proposed claim is as follows.

At every physical cut write F_i for delayed high digit plus low carry plus ten times the reflected carry of the growing row r. Then F_i+F_(i+1) should equal q(i) plus eleven times the sum of the two next carries. Over a run q(i)=9 this alternates F modulo 11. In the even-width q with central value 9, the left opening 5,15 is expected to force the older center r(k) to 4 or 14 depending on parity of the number of nines strictly between 15 and the center. The proposed argument uses the even coefficient of the odd older row at its center. The two extreme states at the opening are distinguished by the same Profile ports used above. These statements are provisional at this commit.
