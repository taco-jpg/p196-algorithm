# Actual32 third is at most9

Status: complete source with independent source-only PASS, Git blob `9f0e0c130c022d7e65a3820f4f1e5c646554ac2c`. Compilation, official replay 和 endpoint audit remain pending.

## Claims 和 actual rows

For original caps 和 each independent offset b=0,80,160:

1. Actual row b+32 has third coefficient at most9.
2. If the SAME actual row b+33 has second coefficient5, then actual row b+32 has first-three prefix[18,1,4].

There is no A-family, predecessor, width or chosen-inlet assumption. The actual row at every phase is rows[b+s]; highCarry at depth2 和 depth3 is kept distinct. Accepted WidthSix supplies all depths. The source imports the source-reviewed but canonical-pending Terminal32SecondOne theorem for the actual32 second coefficient1.

## Same-row bounds

The accepted bulk-head data give actual30/31/32 heads15/8/18. Phase30 has low inlet1, clock1 和 advance0; phase31 has low inlet1, clock0 和 advance0. These closed port facts are stated independently at all three offsets.

The original31 depth2 edge has source[8,a] 和 target[18,1]. Its first coordinate is

`9+(8+(a+c)/10)%10=18`.

Thus the actual quotient is1. The a9/c1 wrap gives second output9, incompatible with output1. For a>=10, the second coordinate is `2a+c-20=1`, so a10,c1. This fixes actual31 second10 和 its actual depth2 high carry1.

Write actual30.take3=[15,a,z] 和 actual31.take3=[8,10,T]. The SAME original30 depth3 edge yields

`(a+1)%10+(15+(a+(z+c)/10)/10)%10=10`,
`(z+(a+1)/10)%10+(a+(z+c)/10)%10=T`.

Splitting the already-bounded outer quotient gives a4 or13. When a4, the second displayed expression is `z%10+4+(z+c)/10`, at most14. Equality14 forces z9,c1. When a13 it is at most13. Consequently actual31 third<=14, with equality14 forcing actual30.take3=[15,4,9] 和 its actual depth3 high carry1.

Now write actual31.take3=[8,10,z] 和 actual32.take3=[18,1,T]. The SAME original31 depth3 edge gives

`(10+(z+c)/10)%10=1`,
`(z+1)%10+(z+c)%10=T`.

The first equation fixes the actual quotient1. The valid z9/c1 wrap gives T0 and is retained. Otherwise z>=10; using z<=14, the second equation is `2z+c-19=T<=10`. Equality10 forces z14,c1. Thus actual32 third<=10, and equality10 links the SAME row31 third14/highCarry3=1 to the earlier row30 equality case.

## Excluding equality10 with the accepted stationary theorem

Under equality10, actual30.take3=[15,4,9]. Normalizing that prefix from the actual low inlet1 gives lowCarry30(3)=0. The original30 depth3 edge already gave highCarry30(3)=1. The SAME actual31 target has highCarry31(3)=1. Actual30 is a nonadvancing clock1 edge.

These are exactly the accepted stationary dual-nine hypotheses at source depth3 和 target depth3. Applying that theorem to the complete original edge30→31 yields False. Therefore actual32 third<=9.

## Fixing the predecessor of actual33 second5

The second endpoint combines the bound with actual32 second1. Its original moving32 depth3 edge has source[18,1,q] 和 target[10,5], with q<=9 和 the actual depth3 inlet c<=1. The second target coordinate is

`q%10+(1+(q+c)/10)%10=5`.

Since q<10, the first remainder is q. Splitting the actual quotient0/1 gives q4. The q9/c1 wrap is not omitted; its output is11, so it cannot satisfy5. This fixes the SAME actual32 prefix[18,1,4].

## Scope 和 status

Only existing accepted physical projections 和 the accepted stationary nine-tail theorem are reused. The imported SecondOne theorem is still canonical-pending. The source does not modify the earlier backward-A producer, claim a whole-A exclusion, or assume periodicity of unknown rows. Seven credited structural declarations are exact copies; four local symbolic arithmetic lemmas are new. No numerical census, solver, constructor, Lean execution, official replay or axiom audit was performed.
