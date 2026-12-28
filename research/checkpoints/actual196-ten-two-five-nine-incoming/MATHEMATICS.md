# SAME actual [10,2,5,9]: both incoming widths

Status: **SOURCE_ONLY_UNCOMPILED**. One complete Lean endpoint gives necessary incoming alternatives. It does not claim that either physical row occurs in orbit196, or that the alternatives are sufficient. Independent source/API review 和 native verification remain pending.

Let d be a canonical actual row at clock k, width W>=5, with exterior [10,2,5,9]. Its SAME actual immediate predecessor p is canonical at k-1 and has width L. The complete column join to d is retained. The conclusion gives W>=8, L>=7, 和 the following disjunction.

| Branch | Width | Source exterior | Low carries c0..c4 | High carries cL..c(L-4) | Additional boundary |
|---|---|---|---|---|---|
| Nongrowing | L=W, L>=8 | [5,1,2,9+5e] | [0,0,0,0,e] | [0,0,0,1,1] | e<=1; L8 implies e1 |
| Growing | L+1=W, L>=7 | [9,12,2+9a,7+9b] | [0,0,1,a,b] | [1,1,a,b,c] | binary a,b,c; L7 implies b1 and c=a; L8 implies b=c |

## Nongrowing branch

The first three paired cells give source columns5,1,2. The fourth is the retained NgCell(0,1,9) wrap from the literal two_eleven_nine_third_scalar: source fourth9+5e 和 reflected outgoing carry1. Both source fourth9 and14 remain in the general result.

Reflection excludes predecessor widths4,5,6. At width7, the exact same carry index is simultaneously low carry3=0 和 reflected carry(L-4)=1; this excludes the width rather than silently choosing one fourth-column arm. At width8, low carry4=e equals reflected carry(L-4)=1, forcing e=1.

## Growing branch

The growing head fixes source first9, low carry1=0 和 reflected carry1=1. Output second2 then gives source second12 和 low carry2=1. The third paired quotient/emission gives source third2+9a. The fourth gives source fourth7+9b. Both parameter bits and the next reflected bit c remain bounded but otherwise unselected.

Reflection excludes widths4,5,6. At width7, central evenness forces b=1, while the shared carry3 imposes c=a. At width8, the shared carry4 imposes b=c. The full vectors retain these equalities on the actual single predecessor, not on separately chosen rows.

## Reuse and actual history

Twelve utility declarations are literal from the saved TwoSixFifteenTenReturnFrontier source58fd806. The nongrowing fourth scalar is literal from the current Task19 source lineage. The measured a4f094 repair changes a different private scalar; the copied NG fourth body is still byte-identical. No new credit or native acceptance is transferred from those copies.

Only Foundation 和 PrefixObstruction are Lean imports. The related Task54 selector says the earlier SAME [10,2+9a,5,9] terminal has a=0, but this module does not import that source-only module.

The earlier interruption RECOVERY.json describes the state at source checkpoint b244a9fd. This author packet completes the source/API sealing obligation; native verification 和 the further return remain unresolved. The possible nongrowing continuation recorded there is explicitly unformalized and is not part of this theorem.

## Reproduction boundary

AUTHOR_INPUTS.json retains seven complete ordinary immutable inputs. check_source.cjs checks exact source/audit maps, all nine callers, thirteen literal bodies, both branches, all retained carry vectors, 和 the concrete width-boundary proof structure. These author checks are not Lean kernel acceptance. No scalar census, original terminal/parser, archive, opaque object, native process, Root ref or workflow action is performed.
