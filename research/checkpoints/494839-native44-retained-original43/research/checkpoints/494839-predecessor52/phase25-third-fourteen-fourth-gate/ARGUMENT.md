# Same original24 to25 fourth/carry gate

## Statement 和 retained physical data

For original caps, b in {0,80,160}, assume only actual25 third=14. Write T for actual25 fourth. The endpoint proves T<=15 和 (T=15 -> actualH25(4)=0). There is no additional width premise; accepted WidthSix supplies5<=width. ActualH26(3) is unspecified.

The reviewed actual24 profile gives second24=3 和 third24 z=9 or18. The reviewed phase25 core gives second25=12. Accepted heads give head24=14 和 head25=8. The same original24 depth5 partial edge therefore has source [14,3,z,w,v], target [8,12,14,T], 和 c=actualH24(5). All source coefficients are at most18 和 c<=1.

Define k=(v+c)/10 和 h=(w+k)/10. These are the actual nested source quotients, both at most1. The three coordinate equations are:

- z%10+(3+(z+h)/10)%10=12.
- (w+z/10)%10+(z+h)%10=14.
- (v+(w+z/10)/10)%10+(w+k)%10=T.

## Source fourth 和 output upper bound

If z=9, the first equation forces h=0. The second then forces w=5. If z=18, the h=0 branch again forces w=5; the h=1 branch forces w=14. The w=9 crossing is retained until the second equation rejects it.

For w=5, either allowed z gives T=v%10+(5+k). Thus T<=15. Equality15 forces k=1 和 v%10=9. Since v<=18, v=9; the actual quotient (9+c)/10=1 then gives c=1.

The remaining w=14 case has z=18. Its fourth output is (v+1)%10+(14+k)%10, at most9+5=14, so it cannot attain15.

Consequently equality15 fixes the SAME source prefix to [14,3,9,5,9] or [14,3,18,5,9], with actualH24(5)=1.

## Full-edge dual-tail obstruction

The closed original port is leftLow(b+24,cut(b+24))=1. Normalizing either exact five-prefix from that port gives lowCarry24(5)=0. The source coefficient at index4 is9. Originalcaps supply the full actual edge at t=b+24 to u=b+25; clock(t)=advance(t)=1. No independent local edge or chosen inlet is substituted.

If actualH25(4)=1, accepted MovingNineTail.moving_nine_tail_dual_impossible applies with d=5, source index d-1=4, source low0/high1, 和 actual target high at d-1 equal1. It contradicts the original full edge. Separately, the actual25 depth4 projection bounds actualH25(4)<=1, so this carry must be0.

The depth5 source inlet 和 depth4 target inlet are kept distinct throughout. There is no clock1 claim about phase25; the tail theorem uses moving phase24.

## Provenance 和 verification limits

Seven private declaration bodies are copied exactly from source2f7b08f6; caps_edge is copied exactly from accepted PrefixWindowCaps4e9b4a7a. All copies are recorded with byte lengths 和 SHA256 hashes in HELPER_IDENTITY.json. The accepted dual-tail theorem is reused directly from bb385ba8. Three scalar lemmas 和 the original-caps adapter are new. No solver, census, finite-profile enumeration, compiler, replay or ref mutation was performed. The source remains uncompiled 和 unreplayed.
