# Signed alternating-sum quotient language: exact head obstruction

**Scope:** A small language of folded rows related to palindromic quotients by11, and a complete two-column obstruction to its all-clock bounded signed extension. No statement about larger alternating sums, variable-time returns, or actual Lychrel existence. No Lean claim.

## Exact alternating-sum grammar

For a raw folded row q (outer to inner), define d_(-1)=0 and d_i=q_i-d_(i-1). The language S requires all d_i in0..9, d0>=1, and at the odd true terminal c=2d_last; at the even terminal no extra condition. S is exactly the set of folded unnormalized symmetric digit sums of 11K with K a palindrome: if K digits are d0,..., the full palindromic sequence is s_i=d_i+d_(i-1), extending by d_-1=d_L=0. Folded source q_s is its outer half; for even quotient length the true center is twice the last chosen digit. Every such q_s has a real positive numeric split, and true reverse-add normalizes the full s sequence to the actual integer 11K. Thus original folded image T(S) is the pal-quotient alias language, regardless of whether 11K has one or two extra digits. S itself needs only the last reconstructed digit as a finite state.

For a physical F, l_i,h_i are the low inward and high outward ports. The emitted raw q'_i=2q_i+l_i+h_(i+1)-10(l_(i+1)+h_i). Define E_-1=0, E_i=l_(i+1)+h_i-E_(i-1). The next reconstructed alternating digit is exactly

    d'_i=2d_i+l_(i+1)+h_(i+1)-11E_i.

For S→S, d,d' in0..9 force E_i in{0,1}, in fact E_i=[d_i>=5] (if E=0, d>=5 would give >=10; if E=1, d<=4 gives <=-1). Matched low/high ports force both adjacent E bits0/1, while an opposite q9 toggles them. Thus a mixed low/high d transition must sum9, with odd-length opposite bridges. At an odd true center, requiring d'_last=(2d_last+l_last) mod10 is precisely E_last=h_last. No-Opp safe F cannot stay S: any high matched category change would violate the required E transition, since E starts0.

For a physical G, canonical shadow z_i=q_i-10h_i+l_(i+1), with tau swapping -1 and10 and fixing0..9, gives q'_i=z_(i-1)+tau(z_i), z_-1=0. Therefore d'_i=z_i+A_i, A_i+A_(i-1)=tau(z_i)-z_i in{-11,0,11}. An actual opposite q9 means z is -1 or10; adding a multiple of11 cannot put either in0..9. Hence ordinary S can never persist across G from S, because q0=d0<=9 and actual growth is then q0=9 with opposite ports. For the bounded signed extension d∈[-1,10], extrema can alternate under an even opposite run, motivating the following exact head test.

## Complete bounded-prefix obstruction

For every actual positive folded row of at least two pairs, q0≥1, 0≤q1≤18. If both reconstructed d0,d1 are in[-1,10], then precisely

    1<=q0<=10, -1<=q1-q0<=10.

No assumptions on other columns or center are needed to overapproximate the next first two pairs: choose either actual inward high carry h2, set l0=0 and compute l1=[q0>=10], l2=[q1+l1>=10], h1=[q1+h2>=10], h0=[q0+h1>=10]. Emit a_i=(q_i+l_i) mod10, b_i=(q_i+h_(i+1)) mod10. F gives q'=[a0+b0,a1+b1]; true G gives [a0+1,a1+b0]. Retain only targets in the same signed prefix range. This relation includes every actual transition (and allows extra inward choices, so no missing real edge).

The complete graph, exact [JS checker](signed-alternating-head-obstruction.js) blob `147ca9dd57278b72fa66f4733236681b9fb58ff0`, has 117 states and 91 arcs. Repeatedly remove vertices with no outgoing arc to the current set. Exact surviving counts are

    52,31,24,20,17,14,11,9,7,5,4,3,2,1,0.

Thus there is no infinite path, and no path of 15 transitions within this head2 range, even with adversarial inward carries. A positive integer's width is nondecreasing and eventually at least four digits (positive reverse-add grows every step), so no infinite actual orbit can stay in the signed extension at every clock.

Equivalent endpoint reasoning: recurrent head from1 must go to2; then either 2→5→10→1 (A=FFFG) or 2→4→9→10→1 (B=FFFGG). Write b=q1 at head2. Range at each next first pair and actual high-bit thresholds force A b=12 (the only other candidate9 produces q1=10 upon returning to head1, so next head grows instead of the requisite F). On A, q1 at returned head1 is at most3. B requires b=4 or7, and its two actual G transitions restore head1 with q1=0 or1. Hence after B neither A nor B can start again, and A cannot repeat itself. The finite graph above independently checks all transient starts and the exact shortest uniform limit.

No higher prefix or wider signed range was tested. This does not exclude variable-time returns to S or signed tapes with larger d, only the stipulated range at every clock.
