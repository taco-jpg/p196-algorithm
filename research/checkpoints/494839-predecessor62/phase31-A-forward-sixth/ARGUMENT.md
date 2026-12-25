# Three forward sixth histories for original A

Status: complete source; independent review, compilation, canonical replay 和 endpoint axiom audit pending.

Assume only original capsB width rows=true, independent b0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6]. Reviewed A4 supplies four correlated actual26 prefixes. In every case, actual26 third is1/10, fourth3/12, fifth3/12. The earlier-five API gives actual28[9,7,13,8,12] 和 H27(5)=0; the earlier-history API gives actual29 fifth4/9.

Write V=actual26 fifth,r=actual26 sixth,c=H26(6),w=actual27 sixth,d=H27(6),z=actual28 sixth,e=H28(6),F=actual29 fifth. All are the SAME original rows/carries. Actual26 low carry into its sixth coefficient is V/10 for every allowed third/fourth/fifth combination.

The three exact edge equations are:
(r+V/10)%10+(V+(r+c)/10)%10=w;
w%10+(w+d)%10=z;
(z+1)%10+(12+(z+e)/10)%10=F.

The SAME27 high-carry recurrence adds(w+d)/10=0. Actual coefficients are<=18; actual suffix carries<=1. Nothing chooses c or e.

Actual28 with F4/9 gives(z,F)=(1,4),(6,9),(10,4),(15,9). Actual27 then gives(w,d,z,F)=(0,1,1,4),(3,0,6,9),(5,0,10,4),(7,1,15,9).

Actual26 fifth3/12 makes its sixth-output high summand at least2, excluding w0. Exact inversion leaves:
- w3,d0,z6,F9: r0, or V12/r9/c1.
- w5,d0,z10,F4: r2 or11.
- w7,d1,z15,F9: r4 or13.

The r9/c1 wrap remains, only when actual26 fifth12. H26(6) is unspecified in other branches. The public conclusion keeps all26--29 correlations.

Width>=7 is derived. Accepted width>=6 is reused. If width6, actual27 sixth equals its physical scalar tail10/4/16 at b0/80/160. Each contradicts actual27 sixth3/5/7. No extra width premise.

The public adapter projects actual26.take5 from the four A4 tuples and invokes one actual-row core in all four cases. Six structural helpers are copied exactly from ff4a. One take/getD helper,four scalar lemmas,one private actual adapter 和 one public consumer are new.

No whole-A/B exclusion, ordinary196 entry or P196 decision. Active34 source/configuration unchanged.
