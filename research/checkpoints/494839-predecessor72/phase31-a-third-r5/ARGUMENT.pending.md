# Original A3 R5 eighth refinement

Status: symbolic argument checked; full Lean adapter pending. No native/solver/census/archive/ref action.

Scope: original caps,b0/80/160,31[8,10,10,9,13],27[14,13,6,4,6],25[8,12,10,5,11],23seventh5. Exact sources04313522c41ae0bebf972b6fe5a3d938aec3cd02,79c778c84f21420ff8a848721bde58f38d7d21c2,4f56db532dbea37c02c9350138bc2e6d76381493. Every coordinate/carry stays on the SAME original row.

Write(P,e,S,U,h,W,Y,f,Z,T)=(21eighth,H218,22eighth,23eighth,H238,24eighth,25seventh,H257,26seventh,27seventh).

Actual21/22 depth8 and H2171/H2270 give(P,e,S,U)=(11,1,3,13),(12,0,4,14),(13,1,7,17),(14,0,8,18). The S9/H2280 wrap emitsU9 and is excluded only by the original U domain. Actual23/24 depth8 plus H2561 give(U,h,W,Y)=(13,0,6,9),(13,1,7,10),(14,0,8,11),(17,1,15,9),(18,0,16,10),(18,1,17,11). Y9 forcesf1.

LetN=20ninth. Actual20 depth9 and20eighth7/16 imply N+7=P or N=P+2. If width9, the genuine20 tailN14/2/8 forcesN14/P12/b0. Genuine21 ninth is then10, contradicting H2180 from the P12 profile. Thus width>=10 with no extra premise.

Actual20 depth10 now gives21ninth>=P-8, retaining the arbitrary nonnegative low modulo summand. The high summand for20ninth4/13,5/14,6/15,7/16 is at least3,4,5,6 respectively.

ForU18/h0, P14/e0/S8. Letn=21ninth,a=H219,v=22ninth,d=H229,x=23ninth,c=H239. Exact equations: (n+a)/10=0,n>=6;v=(n+1)%10+(n+a)%10;x=v%10+(8+(v+d)/10)%10;(x+c)/10=0. Forn6..8, v13..18 andx>=12. Retainedn9/a0 givesv9,x17/18. Contradiction. ThusU18 forcesh1,W17,Y11.

ForU14, P12/e0/S4 andn>=4. Same21/22 ninth equations imply23ninthx>=5; actualh0 givesx+H239<10. Actual23 ninth outputv=(x+1)%10+(x+H239)%10 is9 or>=11, preservingx9/H2390. Actual24 ninth gives25eighthF=v%10+(8+(v+H249)/10)%10>=10: v9 gives17/18,11<=v<=18 givesv-1. Actual H257 recurrence and bit bound therefore forcef1.

Actual25 depth6 withH2561 gives26[17,5,1,12,3,2]. Depth7 givesZ=(Y+1)%10+(Y+f)%10, so(Y,f,Z)=(9,1,0),(10,0,1),(10,1,2),(11,0,3),(11,1,4). ThereforeH2660 and actual26 depth7 givesT=Z+2.

Final seven paired tuples(P,e,S,U,h,W,Y,f,Z,T):
(11,1,3,13,0,6,9,1,0,2)
(11,1,3,13,1,7,10,0,1,3)
(11,1,3,13,1,7,10,1,2,4)
(12,0,4,14,0,8,11,1,4,6)
(13,1,7,17,1,15,9,1,0,2)
(14,0,8,18,1,17,11,0,3,5)
(14,0,8,18,1,17,11,1,4,6)

H267,H277,H248/H249 and later carries remain unspecified. Necessary profile only, not whole-R5 exclusion or existence.
