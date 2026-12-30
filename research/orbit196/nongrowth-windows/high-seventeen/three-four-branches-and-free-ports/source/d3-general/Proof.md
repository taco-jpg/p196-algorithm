# ElevenThreeFreePorts — conditional local profile

Status: SOURCE_ONLY_UNCOMPILED. The full30 Lean theorem and imported literal audit are saved. One author comparison passed258 checks with12 findings. No Lean execution, kernel replay, actual196 attachment or P196 closure is claimed.

## Exact mathematical statement

Use the same width L and index 0<i<L for admissible rows D,U,R,Q. D,U,R are nongrowing and Q is growing. Preserve the seven local maps D→U,U→R,R→Q at i−1 and i, and Q→S at i. Assume D(i−1)=11,D(i)=3, reflectedD(i+1)=1, and previous lowerD/U/R=0/0/1.

Let x=reflectedU(i+1), y=reflectedR(i+1). Both remain arbitrary carry bits. Then

U(i−1)=2, U(i)=8;
R(i−1)=4, R(i)=16+x;
Q(i−1)=10, Q(i)=12+2*x+y;
S(i)=4+2*x+y, hence4≤S(i)≤7.

The theorem additionally returns the exact twelve current/next/reflected carry values:
D:(1,0,0), U:(0,0,0), R:(0,1,1), Q:(1,1,1).
The tuple order is lower(i), lower(i+1), reflected(i).

## Derivation

At each admissible column, the lower numerator lies between10*lowerNext and10*lowerNext+9. The reflected numerator lies between10*reflectedCurrent and10*reflectedCurrent+9. These exact inequalities determine all16 needed carry values from interval arithmetic over free bits, without enumerating finitely many putative orbit states.

For D the previous/current coefficients11/3, lowerPrevious0 and reflectedNext1 force (lowerCurrent,lowerNext,reflectedCurrent,reflectedPrevious)=(1,0,0,1). Substitution in the two nongrowing equations gives Uprevious2/current8.

For U, free reflectedNext x and lowerPrevious0 force ports(0,0,0,0); the next coefficients become Rprevious4/current16+x.

For R, free reflectedNext y and lowerPrevious1 force ports(0,1,1,0); the next coefficients become Qprevious10/current12+2*x+y.

For Q, the previous lower carry and next reflected carry remain arbitrary bits. The coefficient bounds force ports(1,1,1,1). The growing balance is
S(i)+10*(lowerQ(i+1)+reflectedQ(i−1))=
Q(i)+Q(i−1)+lowerQ(i)+reflectedQ(i).
Its right side is Q(i)+12 and the subtracted carry contribution is20, giving S(i)=4+2*x+y.

## Scope and reuse

The source contains one public theorem, eleven_three_free_port_profile, with30 explicit inputs and23 conclusion fields. Four private helpers are literal copies of selected4700c958049c3935280600aa27e518f243ef116c. Their earlier mathematical work is reused rather than independently reproved. The sole import is the established Foundation module; its exact source is8a865176625283648a8a20dd2411ed77670eb0a2.

The source never fixes D(i+1), adds a future guard, adds an S admissibility assumption, or fixes x or y. It is distinct from the narrower ElevenThreeEighteenFuture theorem requiring D(i+1)=18. Serotine scope13322 records the assignment and distinction.

The all-Nat author certificate verifies16 exact quotient intervals and seven affine coefficient identities. This source-level certificate does not replace Lean compilation. The existing native365 route remains responsible for compilation, kernel replay and full imported audit; no alternate execution identity or budget is created.

## Reproduction

node Reproduce.mjs reproduces source construction and the author source comparison from the exact included input. It does not run Lean. All first-build, first-comparison and no-edit history is preserved. No prior proof suite is invoked.
