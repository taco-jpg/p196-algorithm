# Exact residual in the proposed backward-closure route

## Result

For a supplied actual row at positive clock k 和 width W>=4, prefix [3,9,2] forces W>=7 和 the SAME nongrowing predecessor [1,9,11] at clock k-1, width W. Its low carries are [0,0,0,1] 和 reflected carries [0,1,1,0]. The full canonical representation, admissibility, next width 和 every emitted-column equality are retained.

For actual prefix [6,18,4] under the same caller guards, the source retains two SAME predecessors: [3,9,2] at k-1 和 [1,9,11] at k-2, both width W>=7. The first predecessor's low 和 reflected cuts are both [0,0,0,0]. Both complete joins are returned, with sixteen row fields. No extra k>=2 caller premise, fourth-column premise or original-history selector is introduced.

The paired source is 484dcd601d5c620942d8c0abf1caa2dec46c6807. Both public types retain all nine callers. New source remains pending genuine review 和 Lean/native verification.

## The omitted wrap

At a nongrowing incoming edge to [3,9,2], the first accepted cell gives old outer1, low1=0 和 reflected1=1. The accepted second-cell identity is the complete relation oldsecond=9+5*low2, reflected2=1. Its low2=0 arm is essential.

The accepted Global theorem applies to the SAME canonical predecessor at k-1. Its literal full5 type needs neither a positive clock nor a width premise. The bound oldsecond<=10 selects low2=0 和 oldsecond9; the oldsecond14 arm is excluded before introducing a third-cell assumption. The accepted third-cell identity at output2 then yields oldthird11, low3=1 和 reflected3=0.

The correlated cells NgCell(1,0,0,3,0,1), NgCell(9,0,1,9,0,1) 和 NgCell(11,0,1,2,1,0) preserve [1,9,11]. Global permits this triple. The proposed blanket obstruction omitted this arm.

## Growing mode

The accepted growing-head equation for output3 gives old outer12 和 low1=1. Put u=reflected1 和 v=reflected2. Both bits belong to the same actual carry function. The simultaneous equations are u=(oldsecond+v)/10 和 (oldsecond+1)%10+(12+u)%10=9.

When u=0, the remainder equation permits oldsecond6 or16 before imposing the quotient; the SAME quotient excludes16. When u=1, it permits5 or15; the quotient excludes5. Thus oldsecond=6+9u. The delayed contribution to output third is6+v or5+v, always at least5. The other summand is nonnegative, so output2 is impossible. R134 checked only this symbolic implication; that participation is not a full-source review.

## Width boundaries

At current W=4, reflection would equate9 和2. At W=5, the surviving SAME predecessor has odd central column11, contradicting admissibility. At W=6, the SAME carry index3 would have low3=1 和 reflected3=0. The source uses an explicitly typed equality contradiction for this collision. No width-five/six corner is silently dropped.

## The [6,18,4] chain

At W=4, reflection would equate18 和4. Hence W>=5. The established Foundation theorem numeric196_width_bounds is applied directly to the supplied current numeral. Canonical width uniqueness binds its returned width to W; 2W<=k+7 then gives k>=3. This supplies the exact earlier positive clock. No new general width-to-clock theorem is authored.

A growing predecessor for head6 has second output at most15 by the accepted growing_small_second_bound, contradicting18. In nongrowth, the accepted generic ng_zero_zero at outputs6,18,4 gives [3,9,2] 和 both zero carry arrays. The first public theorem is called directly on the SAME r at k-1. The equalities (k-1)-1=k-2 和 L=W transport the complete next predecessor.

## One fixed local witness

LOCAL_ESCAPE_WITNESS.json records the explicit width-seven chain
1990200 -> 2011191 -> 3922293.
Its complete column rows are
[1,9,11,0,11,9,1],
[3,9,2,2,2,9,3],
[6,18,4,4,4,18,6].
Both incoming edges are nongrowing, with complete digit/carry arrays saved.

This verifies the local wrap in ordinary decimal arithmetic. It asserts no ancestry from196. The static checker evaluates this one supplied witness only; it runs no scalar census or orbit search.

## Closure scope 和 provenance

This is an exact escape in the proposed route, not an exhaustive classification of the55 accepted modules. A complete backward-closure proof still needs a supplier for the surviving actual [1,9,11] row with its exact clocks, widths 和 cuts. The precise R94 reply remains in the ownership record: OneFiveSix covers only [1,5,10], [1,5,11], [1,6,12], [1,6,14], not arbitrary third columns. R134's existing ad1a history-width composition 和 Direct/R94's distinct spatial-state graphs are preserved without repetition.

Thirteen private declarations are literal accepted-source reuse: eleven from FiveNineNine 和 two from TwoElevenThirteen R1. Both complete source/acceptance texts are included in the author inputs. Global's source, full5 type 和 saved accepted intake are bound separately. Root proposed the initial closure route; R126 corrected the missing wrap 和 authors the source. Root's [13,16,0] lane, R134's general clock bridge 和 Incoming's fixed FIVE preparation remain separate.

## Genuine-review audit correction

Root found that the imported examples require their own namespace opens. Current pair484d adds exactly those opens 和 two explicit options before the audit commands. The full source, both raw types831/1426 和 all9+9 callers remain exact. Historical71c7/817bc author checks were static evidence, not Lean parsing evidence. The current audit is still pending actual Lean/native verification.
