# Middle third profiles and the third13 exclusion

Status: complete Lean source; independent full-source/mathematics review closed; full API binding and native compilation pending. P196 and W20 Construction remain undecided.

Write z=Q73[2], u=H73(3), v=H74(3), w=H75(3), t=Q76[2]. The same outgoing run gives b=Q74[2], c=Q75[2] and

b+19=2z+u; c=b%10+6+(b+v)/10; (c+w)/10=1; t=(c+1)%10+(c+w)%10.

The previously derived late-return cover restricts t to0,2,4,7,11,13,16. Pure algebra yields these correlated profiles:

| z | u | w | t |
|---|---|---|---|
|11|binary|1|2u|
|12|0|1|4|
|13|0|0|7|
|14|0|0|11+2v|
|15|1|1|0|
|16|binary|1|2+2u|

The three reverse carries remain separate. caps_profiles attaches all six implications to the same original caps rows at width>=3.

For z13, b7 and c13. The next actual delayed phase74 digit is at least7, hence Q75[3]>=7. The actual w0 forces Q75[3]+H75(4)<=9. Its low carry is1, so Q76[3]=9 or Q76[3]>=15. Yet Semantic's shared caps_phase76_seven_fourth_cover requires Q76[3] in{0,1,2,10,11} when Q76[2]=7. Thus caps_third13_excluded contradicts the same caps hypothesis for width>=4. No finite search is used.

The older Equations source05af3 is retained; the current e664 source adds only run_thirteen_fourth and its audit. Actual source694d and closure722b keep the canonical trace, allowed base0/80/160 and genuine same-row carries.
