# Exact P53 auxiliary-skew rank contact (one literal step)

This is an actual positive rank-migration witness and a finite structural selector, not an all-time decimal Lychrel proof. No recursive prior or successor is asserted.

Let Q=10^117, phi0(n)=10^len(n)+n-R(n), where R denotes ordinary decimal reversal (phi0 is auxiliary, NOT original reverse/add). Define signed cap from raw ASCII
    :4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<
followed by four q=9 cells. Here q=charCode-48, digit skew delta=q-9. Source is exact prefix from MultiwallTimerData Lean blob 00298c7ccb28fc8f200d6d7bc48d21e7c1891b78 (manifest research/checkpoints/multiwall-variable-recharge/manifest.json); the first 51 cells are displayed, two following 9 cells are part of the nominal P53 cap. Construct D0 by taking high digits max(delta,0), low mirrored digits max(-delta,0), producing true width 110. Its 12 genuine auxiliary clocks return the same signed cap with three new decimal digits (Opp terminal); this follows exactly from phi0=D+(nine-complement R(D))+1, complementing the low carry so folded signed differences obey the ordinary raw q transducer with Opp terminal; this auxiliary property alone is not original safety.

Use M=phi0^11(D0)+1, Mplus=phi0^12(D0)+1, and j=113, w=p+j=230. For arbitrary high cap A with literal width w and lower L=M(Q-1)-A in [0,Q^2), the original integer n=A Q^2+L is separated if w<2p. Then F(n)=(A+R_w(L))Q^2+(L+R_w(A)). In the actual addition A+L=M(Q-1), let c_i be outgoing decimal carry (low i=0), W=sum c_i 10^(w-2-i), i=0..w-2 (no top overflow). Actual padded reversal sum of caps is R_w(M(Q-1))+99W. Since M-1 has j digits, R_w(M(Q-1))=(Mplus-M)(Q-1). Thus exact actual sum of output caps is Mplus(Q-1)+99W.

To achieve rank Q'=10Q to a new complementary-cap family with total Mnew(Q'-1), and high cap A'=old output high divided by100, require
    99(A-R_w(A)-W)=(Mplus+99M)(Q-1)-100 Mnew(10Q-1).
Set Mnew=Dnew+1, where Dnew is an arbitrary 110-digit initial signed-skew alias of D0, so phi0(Dnew)=phi0(D0) exactly and all subsequent auxiliary phases coincide. This degree of freedom avoids the mod9 obstruction of a fixed M phase.

One exact witness is
    A=31122843930134649664649539413117527420124213675353324999555500110013558320100017049000010020000010360000061293058549998885156634678393067712479050282688525875814335276705000100000000000000000000000000000000000000000000000000000000
    Dnew=52334698860159409329297978925334065840148338339706650055005329295726615895043867646912920706609614892119366674
with L defined above. The accompanying replay checks actual digit sums and carries, the displayed equality, divisibility by100 of A+R_w(L), true width, both safety endpoints, exact ordinary F(n) equals A'((10Q)^2-1)+Mnew(10Q-1), and exact auxiliary alias. It is a rank-up by one from a genuine finite integer, not merely a polynomial formal equality.

## Search method, finite scope

One targeted linear-integer feasibility solve (p117,j113,w230, m110 auxiliary digits) timed out UNKNOWN. It was not used as evidence. A separate exact factorized solver found the witness. Expand 99=100-1 and solve digitwise signed equation for A-R(A)-W with shifts2, auxiliary Dnew shifts2 and p+3. Scan mirrored A decimal pairs from outside inward, using physical addition carry bits from both sides, signed normalization carries, and two recent signed coefficient/auxiliary digits so high-column checks can be delayed by two. Dnew high/low digit difference is fixed by the prescribed auxiliary signed cap, so local automaton consumes its low digit and determines the mirrored high digit. Keep at most one witness split for each equivalent local transition. Enforce the exact center; then impose consistency of the two auxiliary digit halves by a forward/backward product of the layered automaton. For this representative p117 solve, no state cap hit (max35847 local states; mirrored product maximum140). The resulting literal witness is independently checkable without trusting the search.

## Remaining gap, explicitly tested for this witness

The exact target at rank118 has the intended Mnew, but ordinary forward iteration loses the auxiliary factor-sum class at the first step. At age12 the intended next rank119 is not a literal restart. Nor does it have a same-fold alias to any translated Mnew of the same auxiliary skew at rank119 in the separated complement-cap family: the first pair's required T digit sum is9+delta0=8, whereas actual q at outer two cap ends are10 and0. With actual external carry bits zero and arbitrary interior bits 0/1, the carry-sum equation cannot be satisfied.

Likewise this displayed contact A has no literal digitwise carry-free predecessor within the auxiliary M10→M11 stage. Inverting a carry-free sum stage Tprev=M10(Q-1) requires Aprev-R(Aprev)=A-R(Tprev); unique signed mirrored skew peeling fails at the 57th pair (zero-based index56) within actual digit bounds. These are scoped failures of this witness, not a negative result for the full contact grammar. A different solution might satisfy an actual full 11-clock prior. Neither a recursive return nor a fixed-root infinite-safe path has been proved.
