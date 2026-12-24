# Actual nongrowth reset image

Status: source-only proof attempt, uncompiled. No native Lean, checker, queue request, enumeration, trajectory search, or external publication was performed. Source and accepted dependency hashes are in source_status.json.

## Statement

Let p be one bounded symmetric original coefficient word of width L with actual terminal carry0. Suppose j+5<L and its six consecutive coefficients are0,0,0,9,4,H, with10<=H. The actual nextColumns p L has coefficients0,0,18,9 at positions j+1 through j+4, followed by a coefficient at most17 at j+5.

## Actual forward carries

The incoming carry at j is binary by the accepted carry_bounded theorem. The zero at j resets carry p(j+1) to0. The following two zeros retain0 at j+2 and j+3. Passing the nine with inlet0 retains0 at j+4, and passing the four retains0 at j+5. All of these are direct equations of the same original carry recurrence.

## Actual reflected carries

The accepted folded_carry_transition at j+5 gives carry p(L-(j+5))=1: H is in10..18 and its actual input carry is binary. This is exactly the reflected inlet of the four at j+4. The four emits reflected carry0 into the nine at j+3; the nine with that inlet emits reflected carry0 into the zero at j+2; that zero emits reflected carry0 into the zero at j+1. Every reflected index equality is retained explicitly in the Lean source.

## Emissions

The accepted folded_emission_no_overflow applies at each of the five positions because the actual terminal carry is0. The first four emissions therefore use original coefficients0,0,9,4 with actual inlet pairs(0,0),(0,0),(0,0),(0,1), giving0,0,18,9. At the final high coefficient, the actual forward inlet is0 and the reflected inlet remains binary. With10<=H<=18, the two output digits sum to at most17.

No independent inlets are selected, and no orbit membership or palindrome conclusion is asserted by this local image lemma. The parent task owns its composition with the pending forced-eighteen extension for the exact four-step0100 clock.

All proof bodies are supplied. Constant closed arithmetic rewrite goals use guarded tactic sequencing so no extra goal is assumed after a reflexivity-closing rewrite.
