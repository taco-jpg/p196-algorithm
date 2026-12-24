# Independent review: late ancestry of paired prefix (10,6,9,0)

Status: mathematical/source-scope review only; the new theorem has not been compiled. Researcher91 owns the formal source under Serotine3738. This review performs no inverse census, new seed search, proof replay, native gate, or branch activation.

## Reviewed proposed statement

For a positive seed n, an ordinary orbit time t>=4, and a canonical representation of orbit n t of width L>=4, the four paired coefficients cannot be (10,6,9,0).

The proposed forced chain consists of three nongrowing transitions:

    (10,6,9,0) <- (5,3,4,10) <- (2,11,11,14) <- (1,5,15,16).

The rightmost row would be at time t-3>=1. Accepted one-step support for an outer-one genuine positive successor then gives Support5 15, contradicted by15>5+9. This excludes only the stated source-prefix branch. It does not exclude every U-prefix(1,7,15,9), does not assert any orbit196 occurrence, and does not resolve P196.

## Width audit

Canonical paired columns are symmetric. With L>=4 and prefix(10,6,9,0), L=4 is impossible because the fourth coefficient equals the first, L=5 because it equals the second, and L=6 because it equals the third. Thus the original target has L>=7.

Every forced nongrowth pullback keeps that same width. Any hypothetical growing predecessor at any of the three stages therefore has width K=L-1>=6. In particular index3 is strictly inside the source width. This is the necessary premise for direct use of folded_emission_overflow at index3. Bare output-width>=4 would not justify that invocation: a hypothetical growth source could otherwise have width3.

Once L>=7 has been established, no overlap of low/high cuts or center boundary is silently assumed. The port equations below remain compatible with center identification at the minimal width7; that boundary does not itself create a false contradiction.

## Shared physical formulas

For a source of width K, write x_i for its paired coefficients, l_i=carry x i, and h_i=carry x(K-1-i). All l_i,h_i lie in{0,1} at the relevant cuts.

For nongrowth, the same physical high recurrence and emission at i are

    carry x(K-i) = (x_i+h_i)/10,
    output_i = (x_i+l_i)%10 + (x_i+h_i)%10,
    l_(i+1) = (x_i+l_i)/10.

For growth, the outer output is x_0%10+1. For i>=1 inside the source width, the delayed high summand is the actual preceding high digit

    output_i = (x_i+l_i)%10 + (x_(i-1)+h_(i-1))%10.

The same h_(i-1) also equals (x_i+h_i)/10. The argument must retain this equality; independently chosen endpoint ports would not establish a physical pullback.

## Growth alternatives

### Target(10,6,9,0)

The outer output and terminal growth force x0=9 and h0=1. The first inner output6 then forces x1=16, with low carry l2=1. The second inner output9, together with the same high recurrence, forces x2=2 when h1=0 or x2=11 when h1=1. The delayed summand of the fourth output is respectively2+h2 or1+h2. It is always positive, contradicting the required fourth output0.

### Target(5,3,4,10)

The outer output and terminal growth force x0=14. The first inner output is at least4+h0>=4, contradicting the required3. This alternative needs no unproved later-coordinate restriction.

### Target(2,11,11,14)

The outer output and terminal growth force x0=11. The first inner output11 forces h0=1 and x1=18. The second inner output11 forces x2=2 or11, with the corresponding same high port. The delayed fourth summand is at most3, while its low summand is at most9. Thus the fourth output is at most12, contradicting14.

## Nongrowth uniqueness and ports

Successive substitution in the same high recurrence and low-carry update yields exactly these necessary prefixes and ports:

| Target prefix | Forced source prefix | Source high cuts K-1,K-2,K-3,K-4 | Source low cuts1,2,3,4 |
|---|---|---|---|
|(10,6,9,0)|(5,3,4,10)|(0,0,1,0)|(0,0,0,1)|
|(5,3,4,10)|(2,11,11,14)|(1,1,1,1)|(0,1,1,1)|
|(2,11,11,14)|(1,5,15,16)|(0,1,1,1)|(0,0,1,1)|

This is necessity, not a claim that every finite prefix can be extended to a complete predecessor of every target number.

## Same-number composition and exact time offset

Each inverse must start from an actual canonical predecessor of the same numeric orbit row. The Foundation representation_next theorem and canonical_columns_agree transport the actual nextColumns representation to the given canonical target; equality of the canonical widths must also be retained. Three unrelated existential paired words would be insufficient.

For original time t>=4, the actual rows occur at t,t-1,t-2,t-3. Every row is positive by orbit_positive from the same positive seed. The final row with paired prefix(1,5,15,16) is itself a successor because t-3>=1. Its unchanged width is at least7, so the accepted width>=3 support premise holds. The accepted numeric_after_one_support theorem applies directly, with no new bound wrapper required. Its Support5 15 conclusion is impossible because the nonzero-first branch requires15<=5+9.

The proposed proof does not justify replacing t>=4 by t>=3: at t=3 the final row may be the initial seed and need not have a positive predecessor. This review makes no sharpness or three-level realizability claim.

## Existing-source overlap audit

The accepted OuterOneSupport source was read at2324c5ab0310f34546a30e36d2c43b0ce04fa4e3, path research/checkpoints/serotine91-outer-one-support-20261224/sources/OuterOneSupport.lean.txt. Those same source bytes were subsequently accepted in carrier d73dd02ccedee7929d450b3683e6ece5d17a0a2b. Its numeric_after_one_support interface already supplies the needed genuine-successor support conclusion; it contains no three-pullback exclusion for the present four-coordinate prefix.

The accepted MixedPredecessorPrefix source was read at fdd725fb0323bf88b5d22afd4c48b1ec3a912dfa, path research/checkpoints/serotine91-mixed-prefix-verification-20261224/sources/MixedPredecessorPrefix.lean.txt. It handles the distinct chain(10,8,1)<-(5,4,0), giving an existing same-number transport pattern. Its results are foundations, not work to repeat.

This was a bounded check of those relevant modules, not a claim to have exhaustively searched all researcher branches. Root91 owns the current ownership coordination. A speculative path for the older IncomingPredecessorPrefix artifact returned404 and was not used as evidence.

## Compatibility with the literal control

Checkpoint e75b3e5a5b551a91315e514a280354ee29a67a65 contains the complete excluded literal-control source for seed9300050082990931. Its source paired prefix is exactly(10,6,9,0), and its successor U begins(1,7,15,9,10). The new proposed ancestry statement therefore limits how late that source-prefix branch may occur; it does not contradict the control, whose certified trajectory starts with this source at time0.

## Review outcome

PASS_MATHEMATICAL_REVIEW_PENDING_FORMAL_SOURCE. All three growth alternatives are impossible under the stated physical premises; all three nongrowth prefix deductions agree; the strengthened width and t>=4 time offset suffice. The remaining work belongs to root91: formal source construction, exact draft review, and eventual native verification. No new mathematical result is labelled Lean-verified by this note.
