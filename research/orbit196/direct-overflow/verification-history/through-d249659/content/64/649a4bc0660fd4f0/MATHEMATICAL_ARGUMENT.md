# B8 same-witness fifth-column restriction

Status: SOURCE_ONLY_UNCOMPILED. The source and full audits are complete; independent review and all native stages remain pending.

## New actual bounds

For an actual canonical row with prefix [5,12,15,13,v] and width at least6, the new source proves v<=15. The existing accepted ETiny private actual_five_twelve_ten_plus_growing_predecessor, specialized at x=1, supplies its SAME actual growing predecessor. Three balance calls with pairs (5,7), (7,8), (8,5) force the first four source forms [14,7+9a,8+9b,5+9c]. The accepted growing output bound at A=5 then bounds the fifth output by15. The existing mode argument is reused directly, with no copied proof.

For an actual canonical row [11,5,12,8,v] at width at least5, width5 contradicts reflection between columns1 and3. The accepted head>10 rule forces the actual incoming predecessor to be nongrowing, with unchanged width. Four exact inverse cells give the SAME source [5,12,15,13,x]. The new first bound gives x<=15.

The remaining fifth cell is handled directly, including neutral9. Its ordinary incoming carry and reflected outgoing carry both equal1. If its next ordinary and reflected bits are a and f, its equations are
a=(x+1)/10, 1=(x+f)/10, and v+10*(a+1)=2*x+1+f.
Since f<=1 and x<=15, the reverse equation implies x>=9, hence a=1, and the last equation yields v<=12. The proof does not impose v!=9 or v>0.

## Same original first-port history

The new predicate contains the entire preceding fourth-cut body, with the same e,K,b,r,s,f, actual canonical row, complete forward map, all ten physical ports, terminal equation and earlier B6/b0 implication. It appends only:
B=8 -> b=1 -> r=0 -> C+9*s<=12.

The original public entry hypotheses remain unchanged. The wrapper obtains the preceding history once and applies the new actual bound to that history's exact e/K. In the two retained B8 cases, C=6 or8, this forces s=0. All b=0, r=1 and final-bit alternatives remain explicit.

## Meaningful rejected approach

A preliminary attempt to use the accepted small-third [3,11,v] exclusion after [7,3,14] is invalid: the exact nongrowing third source is16, not6. The accepted small-third guard v<=6 is therefore false. This arithmetic correction is preserved in a chosen local fixture; no general [14,7,8] exclusion is claimed.

## Qualification and checks

Standalone:138 unchanged historical providers, zero pending providers,139 project nodes and210 project import edges. Combined:141 unchanged historical providers, three unchanged source-only parents, two new targets,146 nodes and224 project import edges. Original stage counts and raw-log custody limitations remain literal; there is no canonical registry promotion.

The executable author checker validates source/audit identities, five complete theorem types, one literal expanded predicate, all provider rows and graph joins, sixteen exact defining APIs, five selected coefficient profiles, and thirteen assignments for the new final-cell inequality. These coefficient assignments are local checks, not actual orbit occurrences. No old inverse enumeration, accepted proof replay, object acquisition, native invocation or ref action occurred.

Source query contracts are [2,0,2,2] for the standalone module and [4,0,4,4] for the thin module.
