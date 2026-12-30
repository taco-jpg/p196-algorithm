# Original A first/second sixth-history refinement

Status: complete Lean source; independent full review, actual compilation, canonical SAME-object replay 和 endpoint axiom audit pending.

All rows/carries are from the SAME original caps. Offsets0/80/160 stay independent; no239-to-0 compression. The public premises are31.take5=[8,10,10,9,13],27A.take5=[14,13,6,4,6], plus the selected25.take5 below. Width>=7 follows from AForwardSixth, rather than being assumed.

## Bound before using the forward alternatives

Reviewed Terminal25TenOneEarlier source4c112 fixes original24 sixth S in1/10 when25fifth=1, or6/15 when25fifth=6. Both actual earlier24 headers are retained: [14,3,18,1,0] 和 [14,3,18,10,9]. Their actual moving24 depth7 gives

x=(y+S/10)%10+(S+(y+d)/10)%10,

where x=actual25six, y=actual24seven, d=actualH247. The low-carry simplification is separately proved for the literal header/S domains. Actual coefficient bounds give y<=18,d<=1, hence (y+d)/10 is0/1. Therefore x<=11 in the first case, x>=5 in the second.

The SAME25 odd stationary depth6 gives r=x%10+(x+c)%10, where r=actual26six,c=actualH256. Reviewed A4 binds (x+c)/10=H255=1 for first,0 for second. Reviewed AForwardSixth supplies the actual r domain, including the valid9/H2661 wrap only when26fifth12. Combining these exact statements gives four paired histories:

|25.take5|25six|H256|26six|H265|27six|H276|28six|29fifth|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|[8,12,10,1,1]|10|0|0|0|3|0|6|9|
|[8,12,10,1,1]|11|0|2|0|5|0|10|4|
|[8,12,10,1,6]|5|1|11|1|5|0|10|4|
|[8,12,10,1,6]|6|1|13|1|7|1|15|9|

H265 is derived from the SAME26 recurrence (r+H266)/10 with actual H266<=1. H266 itself remains unspecified. The result is necessary histories, not an existence assertion or a whole-A exclusion.

## Actual Lean structure

Seven complete private helpers are exact copies from AForwardSixth01ba (six trace to ff4a). Five new small scalar lemmas, two private actual-row consumers, two public endpoints. Imports: four accepted structural modules plus reviewed A-low, A4 和 AForwardSixth. No solver, native_decide, sorry, admit or custom axiom. The earlier partial scalar stage328b78 is preserved.
