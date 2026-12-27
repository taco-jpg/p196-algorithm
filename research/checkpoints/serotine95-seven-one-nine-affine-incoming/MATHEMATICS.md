# Actual [7,1,9+5a] incoming edge — source draft

Status: UNCOMPILED. Static source checks are not Lean verification. No occurrence, global orbit exclusion, original196 entry, or P196 decision is asserted.

## Complete statement

For a≤1 和 a canonical decimal digit representation of orbit196(k) with column sums [7,1,9+5a], the draft derives W≥5 和 k≥3. It selects one SAME canonical predecessor at k−1, with L=W, admissibility, exact nextWidth 和 the complete all-column join. That row is nongrowing, has prefix [3,10,14+2a], low cuts [0,0,1,1] 和 reflected cuts [0,1,1,a]. If L=5 or L=6, a=1. No clock, width, carry port, or earlier-row premise is added to the caller.

## Derivation

The established numeric196 width bounds give W≥3. Width3 would identify columns0 和2, contradicting 7=9+5a. Width4 would identify columns1 和2, contradicting 1=9+5a. Therefore W≥5; 2W≤k+7 gives k≥3.

If the incoming step grows, the accepted growing-head rule applied to output7 gives source outer column16 和 first low carry1. The accepted growing-emission rule then expresses output column1 as (p1+1)%10+(16+h)%10, where h≤1. The second summand is6+h, contradicting output1. The predecessor therefore does not grow.

In a nongrowing step, accepted ng_zero_zero at output7 gives p0=3, low carry0, reflected carry1. Accepted ng_zero_one_up_to_eight at output1 gives p1=10 和 both next carries1. For output9, accepted ng_five_nine_third with incoming low carry1 forces p2=14, next low carry1 和 next reflected carry0. The new output14 subcase solves the exact NgCell equations to give p2=16 和 both next carries1. Together these give p2=14+2a 和 reflected cut a. These are symbolic implications, with no finite scalar census.

At L=5, the third reflected cut coincides with the second low cut; at L=6, it coincides with the third low cut. Both low cuts equal1, hence a=1 in either corner. All cuts refer to the one selected predecessor.

## Reuse 和 limits

Eight complete private declarations are literal copies from accepted TwoElevenThirteenAffineIncomingProfile; one is from accepted FiveNineNineIncomingProfile. Exact saved native acceptance records are bound in LITERAL_REUSE.json. No donor native proof or transcript parser is rerun. The all-times width/clock layout is adapted from R126's shared141218 draft, credited as source work rather than accepted native evidence.

The direct consumer is the [14,3,9] predecessor profile, which supplies [7,1,9+5a]. This draft supplies its next incoming edge. The remaining [3,10,14+2a] incoming analysis is unresolved; no complete predecessor cycle or infinite descent has been established. Compilation 和 genuine review are pending.
