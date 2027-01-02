# Periodic two-cap rec0 renewal — 2027-01-02 Pacific

**UNRESOLVED.** No complete physical cycle or kernel-checked decimal witness.

## Recovery

Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 and CURRENT_STATE blob 84940e5e202cce56bedcf0ad3828ee99536b03e6 explicitly report no accepted all-time decimal witness (reviewed snapshot e879d8e8ca113534f8f0ad56649d1719d42c3b74). Issue 506 open. Saved adaptive branch README blob ef2c7ef41bc16eebf53f9f28aa21c4b6161d2f89 and previous uniform-centre checkpoint a093073a213467919eb8f3746048c0cec02bcf79 inspected; original rec0.tbl read from the requested saved branch. Main lean/lean-toolchain specifies 4.19.0. Serotine registration returned AGENT_LIMIT (409); no private messages accessible and no other agent stopped. The search does not repeat a fixed-centre or uniform bulk search: it retains a nonuniform tile and a separate physical central cap. No claim of exhaustive historical novelty.

## Parameter-uniform transport lemma (paper)

Let C = H B^n J rev(B)^n rev(H), with B nonempty of length m, J a palindrome of either parity, n>=2, all coefficients in 0..18. The original rec0 reduced normalization uses known input carry A_t, a 20-column left tile L_t, normalized reverse W_t on the right, and an extra terminal digit M_t of length G_t in {0,1}. Here P(t,q,C) has q>=1 and the original physical exterior. No padded integer reversal is used.

The carry map of a whole tile is monotone on {0,1}: each digit carry update floor((b+c)/10) is monotone, and composition preserves monotonicity. Every monotone self-map of the two-element chain is constant or identity, hence idempotent. After its first copy, each repeated tile has a stationary carry and identical normalized digit copy. Write the resulting reduced digit string as

    U a^(n-1) V d^(n-1) Z

where U=L_t ++ norm(H) ++ norm(first B), a=norm(stationary B), V=norm(J) ++ norm(first rev B), d=norm(stationary rev B), Z=norm(rev H) ++ norm(rev W_t) ++ M_t. Each piece is independent of n>=2. In particular |U|-|Z|=m-G_t and |U|=|H|+m+20. Fold by adding mirror digits. In the left half, from position |U| (zero-based) onward, the first (n-2)m columns pair a periodic a with reverse(d) shifted by m-G_t. Thus the emitted tile is exactly

    B'[i] = a[i] + reverse(d)[(i+m-G_t) mod m].

After these columns, the remaining middle is exactly the n=2 middle: in each of the two folded halves both relevant streams have advanced by the same whole number of tiles, and the true midpoint moves by (n-2)m. The prefix of length |U| is likewise the n=2 prefix, since its mirrored stream reaches only into the first stationary reversed tile. This yields the full symmetric coefficient identity

    raw(t,C) = H' B'^(n-2) J' rev(B')^(n-2) rev(H'),

where H' and J' are obtained from the actual n=2 folded output, and |J'|=|J|+2m+G_t. This identity covers the entire true centre, including an odd central digit, not just a cylinder or projected frame.

The implemented canonicalization strips whole next-phase W tiles from H' only; then absorbs matching whole B' copies at the end of H' and the two ends of J'. These exact string identities are independent of n. If k exterior tiles and a absorbed copies result, the next reserve is q+k-1 and next exponent n+a-2. No attempt is made to strip into the periodic region or optimize cuts by rotation; the canonicalization is sufficient, not complete.

Write delta=a-2, gain=k-1. Exact width conservation:

    2m*delta + 2*(|Hnew|-|H|) + |Jnew|-|J| + 40*gain = G_t.

If (t,H,B,J) returns exactly after T>0 ordinary steps and D=sum(delta)>=0, E=sum(gain)>=0, choose n0>=2-min(0,prefix delta), q0>=1-min(0,prefix gain). All intermediate ordinary states then meet the hypotheses in every repeated block. Nonpalindromicity follows from the original rec0 exterior at every q>=1: the non-9 W coefficients reset the carry regardless of the centre, and the two physical endpoint digits are distinct in all eight phases (eight direct controls). This is an actual finite-seed implication. At closure 2mD+40E=T/2, so T=4mD+80E and at least one drift is positive. This divisibility is necessary only. No returning quadruple is supplied.

## Executed results

Source periodic_two_cap.js committed at 2fb7e26343158198aa37a6bd62e01636cff0366d; run.json at 6701c68d1a8ecfdd2b68d2ecd0c6395e60b8bcfd. The source function was executed directly in a JavaScript runtime using the fetched table. Reproduce from the repository root with:

    node research/checkpoints/rec0-periodic-two-cap-20270102/periodic_two_cap.js

* 960 stationary-tile and formula checks, each covering both left and right carry maps and the entire n=3 word.
* 4,800 exact full-centre controls at n=2,3,4,9,17; 960 independent BigInt ordinary reverse-and-add equalities and initial nonpalindrome checks; eight exterior endpoint controls.
* 5,136 symbolic seed configurations: all eight phases and all 342 ordered distinct coefficient pairs as period-2 tiles with empty caps, plus 2,400 deterministic random samples of tile lengths 3..12 and variable caps and true middle parity.
* 5,036 cap-limit exits (|H|+|J|>240), 100 horizon exits at 240 ordinary clocks; no repeated quadruple. Maximum observed cumulative exponent and reserve gains were both 0 (not universal bounds). The best retained cap score at >=80 clocks was 60, with exponent drift -10 and reserve drift -1, not a return.
* This is not an all-width exclusion; fixed cut, incomplete canonicalization, finite horizon and nonexhaustive longer-period seeds limit the search.

## Lean

Local command lookup for lean/lake and ~/.elan/bin /opt/lean* returned no executable. PeriodicTwoCapDraft.lean contains an **uncompiled** draft of the two-state carry stabilization and abstract block induction. Neither the actual rec0 adapter nor the full periodic transport identity is kernel-verified by this run. No sorry, admit, native_decide or nonstandard axioms. No CI or fresh kernel claim. Main and accepted records were not edited.

Next constructive target: permit cut rotations and exact transfer of whole blocks between the two caps without losing the periodic spatial phase, particularly on the 100 horizon-surviving configurations. A positive-drift closure with the true J cap still needs to be found.
