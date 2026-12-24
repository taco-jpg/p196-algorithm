# Outer-eleven residual controls: excluded source checkpoint

Status: complete proof source prepared; native compilation, SAME-object official
kernel replay, and expanded imported signature/axiom verification are pending.
This checkpoint does not claim Lean verification.

## Exact scope

There are exactly three public endpoints in
`P196.Actual196NongrowthAdjacency.OuterElevenResidualControls`:
`second_zero_control`, `second_two_control`, and `second_nine_control`.
The only import is accepted `P196.Foundations.LychrelDigitSums`.

For each displayed positive seed, the statement explicitly gives all nine actual
`orbit` values, nine canonical decimal rows with their physical widths, the eight
actual outgoing carries at those widths, first palindrome at time 8, both full
U (time 1) and Q (time 4) pair words, and nonzero modulo 3 / zero modulo 11 at every
time from 0 through 8. The literal clock is [1,0,0,0,1,0,0,0]. Thus the SAME Q has
outer pair coefficient 11 and second pair coefficient respectively 0, 2, or 9.

### Second coefficient 0

- Seed: `10029569`.
- Trace: `[10029569,106621570,181748171,353595352,607190705,1114282411,2257106522,4513124044,8917337198]`.
- Widths: `[8,9,9,9,9,10,10,10,10]`.
- U: `[1,7,11,7,4,7,11,7,1]`.
- Q: `[11,0,14,1,18,1,14,0,11]`.

### Second coefficient 2

- Seed: `10000651969`.
- Trace: `[10000651969,106916251970,186068871571,361247732252,613485474415,1127960058731,2506460755942,5002031401994,9993072703999]`.
- Widths: `[11,12,12,12,12,13,13,13,13]`.
- U: `[1,7,15,10,6,8,8,6,10,15,7,1]`.
- Q: `[11,2,7,8,15,9,9,15,8,7,2,11]`.

### Second coefficient 9

- Seed: `1056979`.
- Trace: `[1056979,10853480,19289281,37587572,65166145,119332301,222566212,435231434,869363968]`.
- Widths: `[7,8,8,8,8,9,9,9,9]`.
- U: `[1,8,12,8,8,12,8,1]`.
- Q: `[11,9,2,12,12,2,9,11]`.

## Proof construction

The digit function is the actual decimal digit `(n / 10^i) % 10`.
A universal modulo bound handles every natural digit index in `Canonical`;
the remaining canonical conditions are finite exact certificates.
All remaining certificates use ordinary kernel-checked `decide`.
The bounded first-palindrome and residue assertions are discharged over Fin 8
and Fin 9 and then transported to the stated natural-index bounds.
There is no external computation trusted as a proof.

The imported audit repeats all three intended statements in full, with actual
orbit, canonical row, carry, first-palindrome, pair-word, and residue terms.
It also prints axioms for precisely the three public endpoints.

## Mathematical significance and limit

Each remaining local 000 class is realizable by an actual positive seed even
under the simple modulo 3 and modulo 11 restrictions and the full displayed
first-palindrome clock. A universal exclusion based only on those local data
would therefore be false. These controls give no ancestry relation to 196.
They do not prove or disprove P196; the unresolved research target is the
specific global ancestry and orbit of 196.

## Integrity and recovery

Source SHA256: 5a27f389e75bfd40f21eecee1f621a4988b7ab97e616c2661bf465bd07852a3c
Source UTF-8 bytes: 8350
Expanded audit SHA256: 2721b295005fd5d28fe8bff3b62ffb03233b0eef85731f202f41b410710a7c4d
Expanded audit UTF-8 bytes: 5919

This source is excluded from the verified build at this checkpoint. Preserve any
native failure before a narrow proof-site correction, without weakening the
three endpoint statements or their audit. The next finite gate must reuse only
the accepted Foundation's exact seven original companions and real receipt,
then build this one module once and replay that SAME object with the fresh pinned
official checker. Do not regenerate or replay accepted mathematical imports.
