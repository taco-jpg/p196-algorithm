# V3ComplementBuffer: actual complementary cap transport

**LEAN-VERIFIED local construction identities.** This package gives complete original W20/V3 junction formulas for a RIGHT cap paired with its reverse coefficient complement, and exact conditions under which a three-coefficient buffer survives an even/odd pair. It supplies no returning source, closed invariant, or decimal Lychrel witness.

## Correlated source and actual carries

All lists are least-significant-first pair coefficients in0..18. Define

\[
D(R)=\operatorname{map}(x\mapsto18-x)(\operatorname{reverse}R),
\qquad \operatorname{word}(A,q,R)=A\mathbin{++}9^q\mathbin{++}R.
\]

The RIGHT cap's actual reverse exit is `highCarry t R`, and its opposing inlet is `capIn t R=1-highCarry t R`. `exitLow t R` is the actual low exit after normalizing R with that inlet. The prefix P must satisfy the actual equation `lowCarry t P=1-rightCarry t`.

`Transport.normalizations` proves both complete normalizations of `P++D(R)`, including all digits and final carries. `actual_opposition` then proves opposite carries at the intervening9 sector. This reuses the published all-length coefficient/digit complement theorem `PaperCarryCentralizer.norm_complement`; the symmetry itself is prior work.

For bounded P and R, `odd_raw_correlated` factors the original output of `word(P++D(R),q,R)` into the actual LEFT port, a transformed upstream prefix, `D(capNext t R)`, the unchanged9 run, `capNext t R`, and the actual RIGHT port. The upstream prefix is `oddPrefix t P R = leftOdd t P (1-exitLow t R)`. The LEFT port remains the literal `leftPort` evaluated at the actual reverse exit of P with that inlet. It is not presumed equal to the next U band.

At an even step, the RIGHT source is nonempty, written `S++[x]`. `even_raw_correlated` uses a source9 run of length q+1 and returns one of length q. Its `evenPrefix` retains every upstream coefficient and the added boundary coefficient from shifted reflection. The even LEFT port equals the next U band by the existing background theorem; the full actual RIGHT port remains explicit.

These are original `MovingWall.mwNextJ` identities. They do not assert accepted edges or an ordinary-integer return before the remaining physical ports and counter conditions are supplied.

## A buffer supplying the actual prefix inlet

Put `Q_t=dual(V_t)`. Its phase rows are `[14,8,8]`, `[13,16,13]`, `[8,14,8]`, `[13,13,16]`, `[8,8,14]`, and `[16,13,13]`. The kernel checks both binary entering carries in every phase. For every bounded P,

\[
\operatorname{lowCarry}_t(P\mathbin{++}Q_t)=1-\operatorname{rightCarry}(t).
\]

Thus `P++Q_t++D(R)` has the required actual opposition for every bounded R. The band beginning `[14,8,8]` is already catalogued in `calculation/decimal_frontier/band-centres/width-eight-census-and-erosion/census/b10_s3.txt`; no new periodic bulk band is claimed.

## Exact word preservation and the remaining boundary condition

At an odd phase with the genuine RIGHT port `capPort t R=V(t+1)`, the actual RIGHT low exit is0. The complete upstream update is

\[
\operatorname{oddPrefix}_t(P\mathbin{++}Q_t,R)
=\operatorname{leftOdd}_t(P,1)\mathbin{++}
\operatorname{defect}_t(\operatorname{lowCarry}_t(P)).
\]

`defect t c` is the next buffer with first coefficient `head(Q_(t+1))-1+c`. `odd_buffer_exact_iff` proves whole-buffer equality exactly when the actual preceding carry is1. With carry0, one coefficient changes. `odd_buffer_next_exit` still gives the correct next carry, but does not establish repeated whole-word preservation.

At an even phase with the actual RIGHT V port, `Even.even_buffer_transport` proves

\[
\operatorname{evenPrefix}_t(P\mathbin{++}Q_t,S,x)
=M_t(P)\mathbin{++}Q_{t+1},
\quad M_t(P)=\operatorname{leftPrefix}_t(P,\operatorname{head}Q_t).
\]

The terminal condition is derived from the actual physical RIGHT port. Whole-buffer preservation holds for every bounded P, and the existing `leftPrefix_bounded` theorem gives the next actual exit.

Define `A_t(P)=leftOdd(t+1,M_t(P),1)`. For even t, bounded sources, and both actual successive RIGHT V ports, `Boundary.paired_buffer_exact_iff` proves that the complete paired prefix is `A_t(P)++Q_(t+2)` exactly when

\[
\operatorname{lowCarry}_{t+1}(M_t(P))=1.
\]

The intermediate RIGHT-cap bound follows from its actual normalized digits. `advance_length` proves `length(A_t(P))=length(P)+1`. The package does not prove preservation of this carry condition under the next pair, a return of P, or the physical odd LEFT port.

## Refill-derived LEFT specialization

`RefillCorrelation` uses the published source `E+(a)=[a,1,8,3,1,4,10,10,13]`, with a≤7. Its LEFT source is `P++D(E+(a))`, namely `P++[5,8,8,14,17,15,10,17,18-a]`. The actual source exit is1; its whole even LEFT image has exit0 and an explicit prefix containing `[13,16,13]`. The next whole odd LEFT image is also an exact list formula.

`first_two_opposition` joins the source and first-successor carries to the existing RIGHT entry relations when t is divisible by6. It does not assert phase2 opposition, closed physical outer ports, or reappearance of the refill source. The original refill target and terminal4/13 gauge remain attributed to their published dependencies.

## Verification and scope

Five Lean4.19 modules expose twenty-two registered endpoints. Independent semantic review checked the original normalizer, actual ports, source bounds, phase reductions, complete list alignments, and the distinction between exact word closure and carry-only closure. Public adaptation changes only listed imports and namespaces.

All five staged public modules compile, independently kernel-replay, and pass the standard-axiom audit. The first four retain their original verification receipt; Boundary was verified separately without rerunning those unchanged modules. The unchanged repository gate subsequently passed:5 changed modules,5 fresh official `lean4checker` replays, and 22 endpoint axiom audits. The gate `python3 tools/verify.py --changed 094ce74b49e51acbe4ef388c24fc46d76f31da8b` took58.374 seconds with532980KiB peak child RSS, one CPU, and an8GiB address-space limit. Only `propext`, `Classical.choice`, and `Quot.sound` were permitted. No changed module reused a prior official replay.

An all-time construction must still preserve an appropriate class of upstream prefixes while accounting for its growth, realize all future physical ports, produce the RIGHT source again, and sustain the original counters. No closed invariant, decimal Lychrel witness, or196 decision is claimed.
