# Arbitrary-width one-gain FGFG scalar obstruction

This completes a specific four-clock scalar architecture, not general
reverse-add safety or the whole-row mask adapter. It allows arbitrary
padded scalar width and arbitrary digits.

Use the exact scalar map and trailing-rank normalization from
[the scalar rank checkpoint](README.md). In a closed four-clock
physical FGFG cycle with one trailing gain e=1 and fixed Δ at the end,
the gain must occur on G: after an actual G the previous scalar output
has at least one leading padding zero (even after stripping its zero
outer signed pairs), so the very next step cannot gain again. Thus put
the gain at the second of the four clocks, and let the first two
normalized widths be L=d+1, the last two d. The cycle condition is

    Φ_L(A0)=A1, Φ_L(A1)=10 A2,
    Φ_d(A2)=A3, Φ_d(A3)=A0,

where all Ai are positive multiples of 11 with nonzero units. Because
the final map is at width d, A0 < 10^d. For the gain A1 must be tight
at width L, with complement endpoints in X1=A1−1. A scalar image is the
magnitude of a symmetric signed decimal polynomial with coefficients
in [−9,9]; when its outer coefficient is nonzero and its width is
tight, its units are the magnitude of that coefficient, and its lead
is that magnitude or one less. Consequently complementary endpoints
of A1 force lead=units=5. The overpadded source A0 must have units5
since the first signed outer coefficient is A0.units−10.
The preceding image Φ_d(A3)=A0 has units5, hence true lead 4 or5
and true width d.

## Exact arithmetic column model

Let Xi=Ai−1. For a padded width D the positive-sign branch is precisely
Xout+10^D = X+R_D X, with usual carries 0..1; the negative-sign branch
is precisely Xout+X+R_D X=10^D−2, with carries 0..2. In the latter the
target low digit is 8, all later target digits 9. Zero Φ yields no
nonnegative Xout. At the gain, the second output before normalization
is the literal padded word 0|X2|9, with its outer zero signed pair
cropped. A2 has nonzero units precisely when the low digit of X2 is
at most 8. The third map is negative because X2 is overpadded by one
and has low digit ≤8. Thus signs of first and third layers are fixed
negative, and those of second and fourth are enumerated.

Read columns from both ends in the common width L frame. At column i
use paired digits (a,b) of X0, (c,d) of X1, (e,f) of the unnormalized
gain output Y2=0|X2|9, and (g,h) of X3 in its own width L−1.
Layer0 consumes a+b and emits c,d; layer1 consumes c+d and emits e,f.
Because removing the outer padded pair shifts the low index of X2
by one, layer2 consumes e_next+f and emits g,h. Layer3 consumes g+h
and emits a and b_next (its reflected high index is one less than
that of the common L frame). Full low/high carries for each layer,
and the pending b,e, form the graph state. Each ordinary transition
chooses a and e_next, performs these four physical column equations,
requires the emitted a and pending e to agree, and stores b_next,e_next.

At the initial pair, a=4,b=0, c=4,d=5, e=9,f=0. The next e is at
most 8 for exactly one gain; next b is 4 or5 for the true A0 width.
The high exit carry of a negative layer is 0, of a positive layer 1;
all low input carries are 0.

At odd L=2r+1, the last two layers have even width 2r, so their cuts
must match after r ordinary pairs. The actual center of X0 is the
pending b; perform the single doubled-digit negative center equation
of layer0, then layer1 at its sign, requiring emitted center e.
At even L=2r, the last two layers have odd width 2r−1. All four layers
read the first r−1 ordinary pairs. At the final common pair, perform
layers0/1 and require their true even cuts to match. The high digit f
of Y2 is now the actual center digit of padded X2. Perform one negative
center equation of layer2 on 2f, and one center equation of layer3 on
twice its emitted digit, requiring the emitted center of X0 to be a.
No future pending digit is used in either closure.

All digits are constrained 0..9, all carry choices are enumerated,
and the graph checks both true centers at every reachable state. All
scalar images preserve divisibility by 11 once a width D is even,
and at least one of the two consecutive widths is even; thus a full
cycle would automatically be in the required 11 sector. No assumption
that these arithmetic constraints suffice for a whole-row mask is made.

## Verified complete result

| second sign | fourth sign | initial states | reachable states | terminal states |
|:--|:--|--:|--:|--:|
| negative | negative | 2 | 72 | 0 |
| negative | positive | 2 | 5 | 0 |
| positive | negative | 2 | 2 | 0 |
| positive | positive | 2 | 2 | 0 |

The exact arbitrary-width graph is complete empty, no cap reached;
603 transition-work events. Independent replay of
`362c218d166ee584f7e21ebe2fc2fea1f9681543` confirmed all four counts.
The finite Lean graph certificate is
`d3469320ed3fd1698ed8329cb4f7e9f80f1db040`, strict Lean 4.19.0
warningAsError and official lean4checker passed. Endpoints of the
finite certificate include exact initial closure, ordinary closure,
both true-center nonacceptance, and the inductive `all_four_empty`
([propext, Quot.sound]). The padded-word adapter above is analytic,
not claimed as a theorem in that finite source.

This excludes arbitrary scalar widths for the stated one-gain strict
FGFG architecture; no general scalar invariant or other variable-time
calendar is excluded, nor is a decimal Lychrel witness established.
