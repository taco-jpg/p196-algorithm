# Original25 和26 exact third-coefficient profile

Status: complete Lean source; independent source review PASS. Actual compilation, official replay 和 endpoint audits pending.

Original caps alone force the actual26 third coefficient x to satisfy x≤4 or10≤x≤13. For q=actual25 third 和 c=actual H25(3), the six exhaustive cases are:

* q9,c1,x0.
* q10,x=1+c.
* q11,x=3+c.
* q14,c1,x10.
* q15,x=11+c.
* q16,c0,x13.

The actual carry remains bounded by1 through the original physical checker. Coefficients12 和13 at actual25 are excluded. Each offset0/80/160 remains independent.

The proof consumes the reviewed original25..28 second-coefficient corec04b, then projects actual27→28,26→27 和25→26 at depth3. No arbitrary inlet, replacement row, stronger width premise, search certificate or original196 verdict is introduced. Six private declarations are exact credited source copies; four new scalar lemmas 和 three public physical adapters supply the result.

Source52d4c4cbe378bac63f8eba0a6897dc513fe8f948,17432 bytes,SHA256b6bb899117b06eae743d790f91e5b3b619b79c55dc8f71bfecb64580e930e1ef. This is source-only work, not an accepted result.

The third endpoint explicitly assumes actual28third13 or18. In the13 branch it forces actual27third6/H27(3)=0 和(q,c,x)=(10,0,1) or(14,1,10). In the18 branch it forces actual27third8/H27(3)=1 和(q,c,x)=(11,0,3) or(15,1,12). The28 premise is not silently inferred; its unconditional proof is separate. All earlier source790e declaration bytes are preserved exactly.

Independent review7f2536ac6647663f06675a3124785f6e60977138 passed for exact source52d4, all13 declarations 和 the full additive packet. No native execution occurred.
