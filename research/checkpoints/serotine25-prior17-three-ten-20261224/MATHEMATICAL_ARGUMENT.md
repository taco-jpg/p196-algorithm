# The exact three-ten inverse with one further actual ancestor

Status: complete uncompiled Lean source `d8fd957dfe4359a3a4fd4cc59f51cd3dfb0a1be48f4339eb45565c8935fa9896`, 8074 bytes, four public endpoints. The intended imported audit `644b13f392257c05cad9be280137404d9859bd062a8859fb94e17875e4cd3d04`, 2884 bytes, separately expands the full ThreeTenCases definition. No native gate has been run or silently appended to another scope.

## Why this exact inverse matters

The separate seven-head continuation identifies a genuine earlier row beginning3,10 in the surviving prior17 history. The next question is its actual predecessor. The one-step inverse must retain growth: the possible source heads are nongrowth1,15, growth12,7, 和 growth12,16. Only one additional genuine predecessor removes the nongrowth1,15 alternative. No third coefficient is fixed or assumed.

## Nongrowth source

Let q be the complete original source of widthL. The actual target has width at least3, outer coefficient3, second coefficient10. If the source does not grow, the actual outer equation is

`3+10*carry(q,1)=2*q0+carry(q,L−1)`.

The original top carry is `0=(q0+carry(q,L−1))/10` 和 the actual low carry is `q0/10`. Together with the original coefficient 和 carry bounds, these force q0=1, low cut1=0, high cut1=1.

Writing a=q1 和 c=carry(q,L−2), the same reflected transition is `1=(a+c)/10`. The same actual emission is `10=a%10+(a+c)%10`. The 38 bounded scalar choices give a=15,c=0. The original forward recurrence gives low cut2=1. The target's nongrowth width is the original L, so L>=3.

## Growth source

If the source grows, the outer equation instead is

`3+10*carry(q,1)=q0+1`.

The original terminal carry1, top quotient, 和 bit bounds force q0=12 和 low cut1=1. Write b=carry(q,L−1), c=carry(q,L−2), a=q1. The backward quotient remains `b=(a+c)/10`, 和 the delayed physical emission is

`10=(a+1)%10+(12+b)%10`.

Its 76 fixed scalar choices leave exactly (a,b)=(7,0) or(16,1). The actual forward carry at cut2 is respectively0 or1. The inner high carry c is deliberately not falsely fixed. The target width first gives L>=2; source width2 would equate q0=12 with q1=7 or16 by physical symmetry, so L>=3.

These two small certificates use ordinary Lean `decide`. There is no graph reconstruction, word census, assertion that arbitrary tails realize these heads, or new proof of any accepted support theorem.

## The extra actual ancestor

For the SAME three canonical rows C→B→A, with A beginning3,10, the raw inverse applies to B. If B is the nongrowth1,15 case, the accepted `P196.Direct196Nongrowth.OuterOneSupport.canonical_output_support` applies to the SAME actual step C→B. Its width-at-least3 premise is supplied by the just-derived original B width. The accepted Support definition requires B's second coefficient to be0 or at most10, contradicting15. Thus B must grow, its head is12,7 or12,16, 和 the actual A width is B's width+1.

This uses researcher91's original accepted support result, sourcef335cfa1, object8531ce0a, actual run51667802971, permanent d73dd02ccedee7929d450b3683e6ece5d17a0a2b. Its literal original module receipt is included separately, with three successful stage commands/log hashes, identical object bytes, seven intended types 和 standard axiom lists. No old proof is reimplemented or replayed here. Original RunAncestry.carry_top is likewise imported, with its unchanged source/object/trace record from the accepted old cache.

## Physical bindings and limits

The canonical one-edge adapter uses original representation_next 和 canonical_columns_agree only at physical positions0,1. The original source width is left independent until nextWidth identifies the actual target width. The two-ancestor theorem retains the supplied actual C→B→A rather than choosing an unrelated inverse. The actual196 adapter uses literal times t,t+1,t+2. It neither assumes nor proves a first-hit time or all-time absence of palindromes.

The two surviving growing heads are NOT removed by the old outer-one support theorem. This packet makes that limit explicit. It supplies a further necessary earlier growth in the same surviving prior17 branch; it does not decide P196.

The six-module old dependency closure is OuterOneSupport, OuterOneSupportWitness, OuterOneSupportScalar, PrefixObstruction, Foundation, 和 RunAncestry. All are already accepted; exact byte binding remains mandatory when a new gate restores their objects. The support3 objects originate from a standalone compile/replay/audit route, so no invented Lake trace/C companions should be required. A later assigned verifier must reuse the existing originals without rebuilding them.
