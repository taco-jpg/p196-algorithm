# Original-future Q3=8 fifth-column join

Status: complete preliminary Lean source, not compiled or accepted. P196 remains unresolved.

The SAME physical rows C,D,E,F,Q have widths W,W,W,W+1,W+1 and the original 0010 predecessor clock. Their outer triples are (3,10,16),(7,1,14),(14,3,9),(5,8,13),(10,17,6), with Q3=8. The original forward hypotheses are Q growth, two subsequent nongrowth cuts, an entire small second profile, and successor coefficient S1=9. They are not replaced by a selected Q4 filter.

The original common forward theorem gives W+1>=7 and two mutually exclusive arms:
Q4 in {1,2,3,6,7,8} with actual carry Q(W-3)=0 and S4=Q4+8;
or Q4 in {10,11,12,15,16,17} with actual carry Q(W-3)=1.
Both arms therefore exclude Q4=0,4,5,9. These four exclusions are derived inside the consumer.

The consumer invokes researcher89's physical_eight_eighteen_fifth_output ONCE with the same rows, widths, carries, heads and Q3=8. Its filtered conclusion gives C4!=12, Q4 in {1,2,3,6,7}, actual carry Q(W-3)=0, and all five linked families. This also eliminates the forward high-cut arm and yields S4=Q4+8.

For X=C4,Y=D4,Z=E4,U=F4,V=Q4, a=carry C(W-5), b=carry D(W-5), d=carry F(W-4), e=carry E(W-4), the retained families are:
(10,2,6,10,1; a,b,d,e=1,1,1,0);
(11,3,7,11,2+d; a,b,e=0,0,0);
(13,7,15,10,1; a,b,d,e=0,0,1,1);
(13,7,16,11,2+d; a,b,e=0,1,1);
(13,8,18,13,6+d; a,b,e=1,1,1).
Every carry is the actual carry of the supplied word. No existence or sufficiency claim is made for these necessary alternatives.

The theorem retains the complete original FourthCorrelations and EightFifthCases predicates, all five fifth families, the explicit Q4 alternatives, W>=6, the actual zero carry, S4 and C4!=12. Its full imported-type audit repeats all27 original binders and expands the fifth-family definition.

Dependencies: original FourthChain7114 is accepted; the common forward source e40985fe/full6 c58f is pending its original one-module/full6 gate. Researcher89's backward producer is frozen at61e7489ed5d10d4bfb479b03c1d9285ccfcab756, source ff34be5b/full22 0020cdfb, and is not yet accepted. The consumer must not enter a verified build until those actual original acceptances exist.

The earlier uncompiled scalar sketch is preserved in superseded-before-scope-correction5072. Its backward proof was removed entirely after the crossed ownership correction. No new scalar certificate or backward proof appears in the replacement consumer.
