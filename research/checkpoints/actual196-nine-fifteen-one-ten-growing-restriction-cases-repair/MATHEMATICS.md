# Complete low-family growing restriction

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

The full theorem for actual canonical columns [9,15,1+9a,8+9b] is preserved. Its nongrowing branch, including L>=9 and all four canonical predecessor histories, is literal. Its growing branch still retains every existing width, clock, join, carry, u<=v, and boundary-port condition.

The added assertion is u=0 -> v+w<=1 on the same growing witnesses. If u=0 and v+w>1, the old bit bounds force v=w=1. The same second predecessor q then has columns [9,3,6,16] by the old formula [9,3+4u,2+10u+4v,2+10v-u+(4+u)w]. Apply NineThreeSixSixteenObstruction.actual196_nine_three_six_sixteen_impossible directly to that q, its canonical history at ((k-1)-1), and its retained L>=7. No new witness is substituted and no carry correlation is forgotten.

The imported obstruction source is still under independent review and native verification is pending for both direct imports. This source is excluded from the fixed eight-module native cohort. The existing eight sources are unchanged. No old proof, diagnostic, original, parser, or opaque object was executed or acquired to author this consequence.

Source and imported audit expose the same complete type with thirteen explicit callers. The small author checks concern only this new exact insertion and interface; they are not a Lean compilation result. The remaining growing alternatives and terminal head10 family are open.

## Source compatibility correction

V1 found that by_contra is unavailable in the exact Std-based supplier closure. This successor replaces only that tactic wrapper by by_cases on the target inequality, returning it directly when true and preserving the same contradiction under its negation. The entire public type and audit are unchanged. The dependency endpoint's duplicated namespace is also corrected. The previous source remains preserved at69f670d3/949d420f. This is a source review correction, not a measured native failure or a native acceptance.
