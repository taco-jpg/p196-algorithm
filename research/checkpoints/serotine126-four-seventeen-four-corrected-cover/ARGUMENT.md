# Corrected FourSeventeen incoming cover

Status: source only, native acceptance pending. Both complete public conclusions are deliberately changed from the rejected b183 source. The original b183/dc10 packet is preserved, together with the actual independent rejection cc9b36bab4fde9a19ede05000d5236528e22e3b8.

## Corrected statement

For an admissible predecessor q of width L >= 4 whose emitted prefix is [4,17,4,9+5*b], with b <= 1, the source proves nongrowth and introduces c equal to the SAME carry q 4. It retains c <= 1 and b+c <= 1 and concludes

- predecessor prefix [2,8,12,4+2*b+5*c];
- low cuts at depths 0..4: [0,0,0,1,c];
- reflected cuts at depths 0..4: [0,0,1,0,b].

The exact three fourth-column arms are (b,c,q3)=(0,0,4), (0,1,9), (1,0,6). The omitted middle arm is necessary.

The actual196 endpoint retains its original twelve arguments, including k>0, W>=5, the SAME Canonical (orbit 196 k) d W witness and its four output coefficients. It produces one actual a at k-1 with the SAME width W and one c equal to that row's low fourth carry. Full output-digit equality and full nextColumns equality are retained.

## Why the correction is necessary

NgCell 9 1 0 9 1 0 satisfies every local premise and refutes x=4 / low4=0. The new private theorem discarded_ng_1_0_9_counterexample states this exact fact and uses unfold NgCell followed by ordinary decide. It contains no native_decide or admitted statement.

The independent rejection also gives the admissible width9 row [2,8,12,9,0,9,12,8,2], with emitted prefix [4,17,4,9]. This is a counterexample to the old generic claim; it is not an assertion about occurrence on orbit196.

## Actual carry argument

The retained growing-head argument sends outer4 to predecessor outer13 with low carry1=1. Its delayed second contribution is3 or4, while the other decimal contribution is at most9. Thus output second17 excludes growth.

The unchanged first three nongrowing cells give predecessor coefficients2,8,12 and actual outgoing lower/upper cuts (0,0), (0,1), (1,0). At the fourth cell let x=q3, c=carry q4 and r=carry q(L-4). Its same-cut equations are c=(x+1)/10, 0=(x+r)/10 and y+10*c=2*x+1+r, with x<=18 and c,r<=1.

For y=9, parity forces r=0 and the emission identity gives x=4+5*c. Both c=0 and c=1 remain valid. The new ng_1_0_9 splits the two binary carries explicitly before omega.

For y=14, parity gives r=1. The high quotient zero excludes c=1, so x=6,c=0. The retained ng_1_0_14 proves that implication. These two output cases give r=b, c<=1 and b+c<=1, with x=4+2*b+5*c.

## Canonical transport and width

The unchanged actual_predecessor helper obtains a canonical row at k-1, its admissibility, nextWidth=W and equality to every current column. It derives L>=4 from W>=5 and nextWidth<=L+1. The corrected generic theorem proves nongrowth, hence L=W. The accepted Foundation canonical_next_no_overflow and value_injective APIs identify every emitted digit with the SAME current d. No independent carry witness is introduced.

## Exact change and reuse

SOURCE_DELTA.json stores four complete source replacements and their exact inverse, plus two complete expanded-audit replacements and their exact inverse. Thirteen previous private declaration bodies are byte-identical. Both public caller frames are byte-identical; their conclusions and proofs are intentionally corrected. Imports, resource options, namespace, endpoint names, source axiom-command order and inside-namespace placement are preserved.

The small 152-assignment scalar calculation is diagnostic evidence only. The current source has not been compiled in this packet. Independent review belongs to R134. Existing native cohorts, source35 and all accepted proofs remain untouched.
