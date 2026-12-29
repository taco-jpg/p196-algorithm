# SAME G11/G4=11/G5=7 subcase: G6 cannot be2

Status: SOURCE_ONLY_UNCOMPILED. Independent source/API review and original native three-gate admission remain pending for these new modules. This is a conditional subcase cut, not a whole-G11 or P196 conclusion.

## Exact new public contracts

- Earlier000ElevenElevenSevenTwoObstruction.physical_seven_two_next_seed: complete9 inputs; retains the supplied ElevenElevenSixthCases u L 7 and adds U6=5,V6=10,R6=1, reflected7=(0,0,0).
- Earlier000ElevenElevenSevenTwoObstruction.physical_eleven_eleven_seven_two_impossible: complete15 inputs on the SAME S/Q/U history; G5=7,G6=2 is impossible.
- Earlier000Terminal100ElevenElevenSevenTwoExcluded.actual196000_terminal100_eleven_eleven_seven_two_excluded: unchanged original23 inputs; preserves the entire prior G4=11 result literally and appends G3=11 -> G4=11 -> G5=7 -> G6!=2.

## Local argument represented in Lean

The existing G5=7 branch has U5=5,V5=11,R5=3, reflected6=(0,1,0). The ordinary sixth carries are also (0,1,0). Write a=U6,b=V6,c=R6 and x,y,z for the reflected seventh carries. The three folded transitions and flat emissions give

0=(a+x)/10, 1=(b+y)/10, 0=(c+z)/10,
b=a%10+(a+x)%10,
c=(b+1)%10+(b+y)%10,
2=c%10+(c+z)%10.

Thus b=2a+x and2=2c+z. Binary z forces c=1,z=0. The exceptional b=9 branch gives y=1 and c=0, so b>=10. Since b<=18, the middle emission gives c+20=2b+1+y. Hence b=10,y=0,a=5,x=0. This is the new SAME U6=5,reverseU7=0 seed.

The retained ancestor has Q5=15 and ordinaryQ6=1. Its growing Q->U map at6 is

5=(Q6+1)%10+(15+reverseQ6)%10.

The second summand is5+reverseQ6, so reverseQ6=0. Its reflected transition then forces Q6=9 and reverseQ7=0; the ordinary transition gives ordinaryQ7=1. Apply the existing accepted growing_nine_tail_from_index to SAME Q/U at start6. Its head condition is the original Q0=10, its width is the original L=K+1, and the active bound comes from existing K>=9. This contradicts reverseU7=0.

## Reused proof and provenance

The generic source is847f19018329d81de8ee7a996c21f66bb92c7077, complete audit98dfd720ee8d8d73c3e9f05861a9c1709fe37442, original acceptance8425cd7f1cc1eda67a5dbce845a027b189886163, original object5d13c107e7494270b4cbb265155e92b6a5a7a45c. Its original three successful stages are reused as recorded; no provider compilation, replay or copied recurrence occurs.

The immediate G4=11 source pair has independent peerddf50dc978c7439b13593040442e30bc1754ea24,37/37, and remains distinct from native admission. All original parents and the SAME selected six-tuple remain in the actual conclusion. Both the other G5=7 continuations and the G5=16 branch remain unresolved by this packet.

Publication base: CP527 af8d1ffb6ca886efd994f180d695b0024347378b. New sourcecommit is null until Root anchors the exact blobs. Root owns native admission and repository refs; this child made no native/parser/ref call.
