# SAME7114 history and original future: Q3=8 fifth join

SOURCE_ONLY, native pending. This is a necessary restriction for one original branch, not a resolution of P196.

The theorem receives exactly the same four physical edges C→D→E→F→Q, widths W,W,W,W+1,W+1, clock0010 和 original heads C31016,D7114,E1439,F5813,Q10176. It adds the original future1000/postS1=9/small final row 和 Q3=8. It does not assume a future Q4-set or an extra predecessor.

The accepted fourth classification supplies C3,D3,E3,F3=17,16,13,3 和 the real carry cuts. Accepted FifthChain7114 gives10≤C4≤13. The new common-forward EightFifthCases supplies the actual Q4 restrictions. The original physical equations at index4 are then evaluated, retaining all carry variables:

X=C4; a=carryC(W-5), b=carryD(W-5), c=carryE(W-5), d=carryF(W-4).
Y=D4=(X+1)%10+(X+a)%10; Z=E4=(Y+1)%10+(Y+b)%10; e=carryE(W-4)=(Z+c)/10; U=F4=(Z+1)%10+(13+e)%10; V=Q4=U%10+(U+d)%10.
Guards:1=(X+a)/10,0=(Y+b)/10,1=(U+d)/10. All a,b,c,d are actual bits. The Lean certificate considers19*2^4=304 bounded scalar inputs with the accepted10..13 range guard.

Exactly eight coefficient tuples survive:

|C4|D4|E4|F4|Q4|
|---|---|---|---|---|
|10|2|6|10|1|
|11|3|7|11|2 or3|
|13|7|15|10|1|
|13|7|16|11|2 or3|
|13|8|18|13|6 or7|

The formal ScalarCases also retains C/D/E/F high cuts for every tuple. In particular C4≠12, Q4≤7, actualcarryQ(W-3)=0 和 S4=Q4+8. The return retains the complete original FourthCorrelations 和 common-forward EightFifthCases. Original word widths are derived to satisfyW≥6.

Dependencies: accepted original FourthChain7114(fe6dc) 和 FifthChain7114(810f); common-forward Incoming10176EightEighteenFifth(e409) is still awaiting native acceptance. No backward producer is independently reproved. Canonical/actual callers remain25-owned. Current Q9/Q17 retry 和 raw592c gate are unchanged.

Verification required: strict compile, official SAME-object replay 和 the one complete public imported type/axiom audit. Two full definition expansions are included. No native run or accepted result is claimed in this checkpoint.

