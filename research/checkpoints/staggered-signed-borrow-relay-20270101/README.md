# Staggered three-pair signed borrow-cap relay (2027-01-01)

**Research checkpoint, not a proof of decimal Lychrel existence.** The original numeric orbit is used throughout. The local environment has no Lean executable or network access for installing Lean 4.19.0; the attached Lean source is a draft, not accepted kernel evidence. The repository foundation `P196.Foundations.LychrelDigitSums` was read from main. The supplied native commit was inaccessible through the connector. No existing native lane is claimed or overwritten.

## 1. Conditional all-time relay with signed debts

Let F(n)=n+reverse10(n) and S0,S1 : Z^2 -> N be representative families. Phase 0 must admit a positive finite original macro length t0, possibly parameter dependent, uniformly above its parameter thresholds. All original states at indices 0,...,t0 are safe and the actual endpoint has the same F-value as S1(y+a,x+b). Phase 1 analogously has a safe actual endpoint coalescent with S0(u+c,v+d). No common calendar, literal endpoint equality or common true width is required.

Set A=a+c, B=b+d, D=A+B. The composite map T(x,y)=(y+A,x+B) satisfies T^2(x,y)=(x+D,y+D). A translated orthant x>=L,y>=R is invariant iff L<=R+A and R<=L+B. Such bounds exist above arbitrary initial coordinate bounds iff D>=0. To enforce both phases, raise the phase-0 guard to l=max(l0,r1-b), r=max(r0,l1-a); set R=max(r,l-A), L=R+A. Phase-1 thresholds are R+a,L+b. Negative individual drifts are therefore allowed.

Use the union of both same-next gauge classes restricted to safe actual states. Equality F(n)=F(s) transfers every positive original clock, but not the actual starting state's safety. Each safe actual endpoint enters the next class. Strong induction on the queried clock proves all-time safety for the union; S0(L,R) is a finite positive seed conditional on the two physical macros. The Lean draft states this against the original Lychrel196 definitions.

D=0 is impossible for positive actual macro witnesses: after two composites the parameters and gauge repeat, so a positive iterate's next value would repeat despite strict increase of the positive reverse-add orbit. Actual recurrent exchange requires D>0, not merely parameter-domain closure.

## 2. Quantitative centered-boundary speed limit

Let B(n) be the LSD-first boundaries between unequal adjacent canonical digits, plus 0 and true width L. Write z=2b-L. For every boundary b' of the actual next value n', there is b in B(n) and sign s=+1 or -1 such that

    |z(b',n') - s*z(b,n)| <= 2.

Proof: align the original digit word with its reflection. Each constant pair-sum overlap starts at a source boundary or reflected boundary L-b. With raw sum q in 0..18, the binary carry map c -> floor((q+c)/10) is idempotent (constant 0 for q<=8, constant 1 for q>=10, identity for q=9). Thus all output digit boundaries are overlap starts or one column beyond, plus the terminal carry boundaries. The next true width is L+e with e=0 or 1. Centered displacement from z or -z is 2h-e with h=0 or 1, at most 2 in absolute value. This handles trailing zeros because padded reflection has the same numeric value as ordinary reversal. Iterating gives a radius 2t after any t clocks, with no horizon or carry-calendar premise.

The Lean draft formalizes the arithmetic core and transport induction; the original numeric run-boundary bridge remains a paper proof. An independent 4000-number literal check passed (diagnostic only).

### Application: independent physical scale exchange requires unbounded clocks

For x,y>=0 let g=x+8,h=y+8 and

    S(x,y)=2*10^(2g+2h+5)-2*10^(g+2h+4)
             +8*10^(g+h+3)-8*10^(g+2)+2*10-8.

Its canonical MS-first word is 1 | 9^g | 8 | 0^h | 7 | 9^h | 2 | 0^g | 1 | 2, true width 2x+2y+38. At x=N,y=2N the initial centered-boundary slopes are -6,-4,0,4,6 times N, with absolute constant offsets <=38. The first actual successor of S(u,v) is the nongrowth word

    4 | 0 | 9^(u+7) | 8 | 3 | 0^(v+7) | 7 | 6 |
    9^(v+7) | 2 | 9 | 0^(u+8) | 3.

For exchange u=2N+a,v=N+b with fixed offsets and large N, this successor has centered boundary -2N-2b-20. If an actual t-clock endpoint from S(N,2N) coalesces with S(2N+a,N+b), then the (t+1)-st actual state equals that first successor. Hence

    2(t+1) >= 2N - |2b+20| - 38,
    t >= N - |b+10| - 20.

No uniformly bounded-clock physical exchange of these independent scales with fixed offsets exists, even allowing same-next gauges of different true widths. A successful relay must use genuinely parameter-dependent unbounded clocks or exchange algebraic roles at fixed spatial slopes. This does not exclude variable-clock relays or other families.

## 3. Exact symbolic checker

The companion checker represents each canonical run by affine length a*x+b*y+c on x,y>=0, aligns source and reflected runs, refuses sign-indefinite/nonpositive overlaps, carries actual digits including the true center, and only certifies safety from uniform mirrored digit or length mismatch. A proposed macro is accepted only when every exact step and endpoint is certified; coalescence is tested by full folded profile equality under a signed translation/exchange.

The example S(x,y) has uniform actual growth calendar 001010001 through the third true growth and all these states are nonpalindromic, but the endpoint has no certified exchange contact to S. No closed pair of physical macros or unconditional seed has been found. No arbitrary finite horizon is used to infer all-time safety.

Local reproduction: python staggered.py. Intended Lean invocation from the repository lean directory: lake env lean ../research/checkpoints/staggered-signed-borrow-relay-20270101/StaggeredCoalescentRelay.lean. No successful Lean invocation or axiom audit is asserted.
