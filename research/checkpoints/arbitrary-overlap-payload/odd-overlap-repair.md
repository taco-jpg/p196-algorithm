# Odd-rank overlap relay and exact +10 repair (kernel verified)

This addendum accompanies `OverlapPayloadRelay.lean` (blob
`f705218c72512128ec6ce0a74816f2fa30a833ad`) and its literal checker.
It proves two finite safe component relations, **not a recurrence or Lychrel
existence**.

Put (t=k+2), (T=10^t), (U=T/10), (V=T/100),
(R=10T^2). Let (J) be a padded (t-1)-digit word with units 1..8,
(K=\operatorname{rev}_{t-1}(J)), and (6\le b\le9), (K\bmod 10\le8).
Choose (1\le d<e\le9); set (a=100J+10e+d), (\delta=e-d),
(m=20-2b). Every digit block below is normalized and the declared width
is actual (no virtual leading zero in the whole numeral).

## Odd overlap

The original source is (N=(R-1)(bR+aT+1)). Its true width is (4t+3).
With first-to-last entries in **low-to-high** order, it has blocks
$
 (T-1,\;10T-a-1,\;T-b,\;a-1,\;b)
$
of widths (t,t+1,t,t+1,1). The first original reverse-add grows to
width (4t+4); its normalized blocks of widths (t+1,t,t+1,t,2) are
$
 (\delta T+10K+b-1,\;T-10J-\delta-11,\;
 (10-\delta)T-10K+1-2b,\;10J+\delta-1,\;b+10).
$
The second original reverse-add is (11P), where the palindromic
quotient (P) has true width (4t+3) and blocks (same widths except
last width 1)
$
 (\delta T+10K+b,\;T-10J-\delta-2,\;
 (9-\delta)T-10K+m-10,\;10J+\delta,\;b).
$
In literal MSD order this is
$
 b\,J\,\delta\,(8-\delta)\,\overline K\,m\,
 \overline J\,(8-\delta)\,\delta\,K\,b ,
$
where bars are padded digitwise 9-complements. All source, first image,
(11P), and (10P) are genuinely nonpalindromes, and
(f(10P)=11P=f^2(N)). Width of (11P) is determined by its actual
value and may grow a second time when (b=9); no artificial padding
or prescribed second calendar is used.

## Exact +10 residual repair

Under the stronger guard (k\ge1), (K\bmod10\le7), replace (N) by
(N'=(R-1)(bR+(a+T)T+11)). The source blocks are now
$
 (T-11,\;10T-a-T-1,\;10-b,\;a+T,\;b).
$
The first image (true width (4t+4)) has normalized blocks
$
 (\delta T+10K+b-1,\;T-10J-\delta-U,\;
 (10-\delta)T-10K-2b,\;10J+\delta-1,\;b+10).
$
The second image is (11P'), with true palindromic quotient
$
 (\delta T+10K+b,\;T-10J-\delta-1-U,\;
 (10-\delta)T-10K+m-20,\;10J+\delta,\;b).
$
Here (J+V) changes only its leading padded digit and has reverse
(K+1). Equivalently (P') replaces the inner markers (8-\delta)
by (9-\delta) and the two complemented payloads by the complements
of (J+V) and its reverse, keeping the literal exterior payload and
center (m). The exact MSD half excluding the center is
$
 X=(bT+10J+\delta)T+(10-\delta)U-K-2.
$
The formal theorem `odd_repair_center` certifies both this quotient and
the actual centered digit. All source, image, (11P'), and (10P')
are nonpalindromes and (f(10P')=f^2(N')=11P').

For (t\ge5), (b=8), (J=50\,2^{t-5}\,46), (\delta=4), this
gives exactly the previous odd Pal8 centered cap (half including
center `850` (2^{t-5}) `464535` (7^{t-5}) `934`).
Taking (J) as the first (t-1) digits of the alternating string
((10-b),(b-1),\ldots), and (\delta=b-1) for even (t) or
(10-b) for odd (t), gives the complementary alternating half
(b((10-b)(b-1))^{t-1}(10-b)(b-2)), center (m).
These literal identifications are analytic specializations of the
formal block/half formulas; the earlier checker independently
verifies actual integer examples, not a new iterative closure.

A different uncorrected specialization uses (J) alternating
(11-b,b) for length (t-1) and the same (\delta). For (b=6,7,8)
both parities and (b=9) even (t\ge4) only (the odd (b=9) case
does not satisfy the stated Good guard), (11P/(100T^2-1)) is the
literal coefficient
$
 (b+1)\,2^{t-1}\,08\,7^{t-2}\,8\,(10-b),
$
where (b+1=10) is a two-digit cap for (b=9). This selected
new rank-factor identity is analytic only. It does not yield a
repeatable rank return. For (b=9) even (t) the candidate new
rank source has actual raw head ([10,1]), and its next G-shadow
fails the existing sparse even family: matching first cells forces
the payload ending 3, then the sparse shadow gives 11 rather than
the required 13. Even its analytically selected (d=0) low-borrow
correction forces ending 4 and gives 12, still not 13. Thus neither
of these static selectors closes the cycle. No further continuation
or general obstruction is asserted.

## Formal verification

`OverlapPayloadOddRelay.lean` immutable blob
`462ab43ad509cca0610ad26b398b11a89e7e80fe`.
Agent strict Lean 4.19.0 and independent root strict Lean 4.19.0 plus
official `lean4checker` both returned exit 0. All nine printed endpoints
depend only on `propext`, `Classical.choice`, `Quot.sound`.
The theorem names are `odd_repair_center`, `odd_source_factor`,
`odd_repair_factor`, `odd_safe_relay`, `odd_repair_safe_relay`,
`odd_component`, `odd_repair_component`, `odd_bounds`,
`odd_repair_bounds`. Original `step`, `Palindrome`, and
`SafeComponent.Connected` are used unchanged. The block proofs use
exact digit reversal and column carry relations, actual width bounds,
and an explicit near-palindrome adjacent-pair safety witness; no
unproved axiom or computational shortcut is used.

The original literal checker `verify.js` (blob
`42b95ad1e3b3b98d0f9574041b39a484c78d1e17`) covered 23,178 even,
30,324 odd cases (including 191 unsafe low-b cases, excluded from
the high-b theorem), 7 repaired and 28 complementary specializations.
These are diagnostic checks, not the formal proof.

**Gap:** a second genuinely reusable component edge changing the
parameters repeatedly remains missing.
