# FGGFF insertion after a fixed three-cell head

This is a **finite exact architectural exclusion**, not a decimal Lychrel
existence result. The proposed macro was a literal F,G,G,F,F (two actual
growths) with retained ordinary folded prefix
`P=[4,16,17]`, variable suffix V, and unchanged true even/odd center:

    q = P V  ->  P d V

No repeating insertion of this specified type is possible. Other
FGGFF families, variable clocks and different insertions are not excluded.

## Physical column product

For each original clock, at an ordinary folded column q the incoming
cut is (l,h), the outgoing cut (l',h'), and the two original digits emitted
are A=q+l-10l', B=q+h'-10h. The low/high carry conditions are
l'=[q+l>=10], h=[q+h'>=10]. A flat clock outputs A+B; a growth clock
outputs A+B_prev (the initial pending B_prev is the actual new leading1).
The five-layer cut records the ten physical bits and the two pending
growth high digits. A shifted-tail word accepts only when the final
column output is the preceding input label, except at the insertion
position. There is no artificial central padding.

The required clock head waveform is (4,9,10,1,2,4). With q1 required
to return to itself, q1 must be 16, its physical waveform
(16,13,3,4,8,16). To see the necessary choice, q1 before first F
must be 9 or at least14. Values9/14 yield post-GG q1<=1;
values>=17 yield post-GG q1>=5, incompatible with the next low-head
two flats. For 15/16 the post-GG value is 2q1+u-29, u a bit;
the two flat outputs give 4 times this plus 2v+w. Equality forces
q1=16,u=1,v=w=0. The q2 return similarly forces17: with its initial
incoming cuts matched11, q2=z, first F value A=2z-19+u;
first G B=A+4+x-10[A>=9], second G C=B mod10+3+y.
Here x,y are the physical high outgoing bits. The last two flat
rows have matched00 at q2 and require C=3 or4, final
z=4C+2v+w. Testing these seven required possible z=12..18 by
the displayed exact equations yields only z17,u0,C4,v0,w1.
Thus the q2 waveform is (17,15,10,4,8,17). The checker starts from
exactly these forced waveforms and all four resulting cut states.

For an even source, the first G creates an odd center from the previous
high emitted digit (twice that digit as a raw center); the second G
converts that center to the one extra ordinary pair. For an odd source
the first G creates the extra pair, the second returns to odd width.
At every genuine odd terminal the even raw center c must satisfy
h=[c+l>=10] and its emitted digit is c+l-10h; at even terminal
the two carry bits must match. A flat odd center maps to twice its
emitted digit. The last extra ordinary output is the last source
label, and the final center must equal the initial center.
Safety is tracked physically: the first F has positive carry from q1,
the two G images have unequal endpoints, the last F has the forced
inward carry from the head3 waveform, and the remaining F must have
at least one actual carry.

## Exact finite receipt

The complete hosted checker (no cap hit; work 1,160,590):
- 5,659 reachable shifted-tail states; 5,963 edges; 168 first edges.
- all even and ten odd centers included; empty suffix accepts none.
- reverse terminal live set 296 states, 334 internal live edges.
- only first-column relations (old q3, inserted d) are
  (3,2), (3,6), (9,6), (9,10).
- therefore the inserted d never is a possible old q3 for another
  insertion; no two successive actual macros of the specified form.
- independent reverse subset automaton has zero recurrent accepting
  states in every center class. 27 representative literal source
  integers checked by BigInt against the original five decimal
  reverse-add steps, actual width calendar, center, full folded
  insertion and all-endpoint nonpalindromicity.

Checker blob `fc7836b64baa50ca8d74dae7e0030d5df3cb7f8f`.
Lean source `lean/P196/Foundations/FGGFFInnerInsertion.lean`, exact
blob `6bc8b3dae563ea6645a8f85b212c87e42c767fa4`, independent strict
Lean 4.19.0 + official lean4checker PASS. Three concrete finite
literal insertion routes d=2,6,10 (original numeric step, exact
raw words, true widths, centers, and no palindromes) are axioms-free.
The theorem `no_two_gates` gives the immediate conditional
obstruction from the checked first-column relation. The all-width
graph enumeration and its physical adapter are the separate
checker/arithmetic proof above, **not** claimed as kernel-certified
completeness in this Lean file.
