# Task35: retain the full actual [1,5,12,9] history 和 force a=0

## Status

SOURCE_ONLY_UNCOMPILED. One full public theorem, one imported audit 和 no new private inverse proof. Author44/0; whole-module genuine 和 native verification pending. Task30's whole-module genuine gap remains explicit.

## Exact interface change

The whole1225-byte Task30 type is retained. One ten-byte insertion appends `∧ a = 0` inside its existing existential body, producing1235 bytes. TYPE_EXTENSION.json preserves the unique forward frame 和 exact inverse.

SAME p,a,b,c,t remain, together with W≥8, both clock facts, canonicality at k−1, widthW−1, admissibility, overflow1, nextWidth=W, full column join, all low/high carries 和 the old a1→b1 guard.

## Proof

The existing Task30 tuple is returned unchanged, with only a=0 proved afterward. If a≠0, a≤1 gives a=1; the retained guard supplies b=1. SAME p then has prefix[10,13,17,1+9c]. W≥8 gives W−1≥5. Task34 is applied at exact clockk−1,widthW−1 with p's actual canonical proof 和 its own four prefix equalities.

Inside Task34 the terminal clock is three further nested predecessors, here ((((k−1)−1)−1)−1), with widthW−1. No local row is promoted into orbit196 和 no Nat clock expression is flattened.

## Precise remaining rows

After a=0, the prefix is [10,4,8+9b,1+9c], low carries[0,1,0,b,c], high carries[1,0,b,c,t].

| b | c | Syntactic prefix retained by this selector |
|---:|---:|---|
| 0 | 0 | [10,4,8,1] |
| 0 | 1 | [10,4,8,10] |
| 1 | 0 | [10,4,17,1] |
| 1 | 1 | [10,4,17,10] |

This table does not establish feasibility or occurrence. Every canonical, width, join 和 carry constraint remains; t is still a bit. Root's separate Task36[10,4,17,10] cut is not consumed here.

## Existing larger return families

Task26 s=0,v=1 supplies SAME q=[1,5,12,9] at clock(k−1)−1,widthW. Task35 describes its next predecessor at (((k−1)−1)−1),widthW−1. Task26's s=1 return[2,11,9,1+7v] remains.

Task27's wrapped[5,2,9,18] branch with sW=0 supplies p4W at clock((k−2)−1)−1,widthW−1. Its next predecessor has clock(((k−2)−1)−1)−1,width(W−1)−1. The wrapped sW=1 return[2,11,9,8] remains. The regular[5,2,14,17+j] branch, its j=0 selection 和 later[2,11,9,1] return remain.

Task28 embeds the affected p4WR at exact clock(((k−14)−2)−1)−1,widthNH−1. Its full existing history is not rewritten. No whole[1,5,12,9] arm,[1,6,15] frontier or[2,14,14] family is declared impossible here.

## Imports 和 reproducibility

Only Task30 和 Task34 are imported. Against union122, nine suppliers expose24 endpoints; this attachment gives ten modules/twenty-five endpoints over accepted Foundation, Prefix 和 Std. It is separate from Task34's seven-module/nineteen-endpoint minimal cut. The current three-target runtime is unchanged.

AUTHOR_INPUTS.json contains complete direct-parent source/audit interfaces. Running `node reproduce.mjs` checks actual source/audit/API texts, the entire parent inverse, identical returned tuple, exact calls 和 import order. No Lean, network, native tool or original intake is invoked.
