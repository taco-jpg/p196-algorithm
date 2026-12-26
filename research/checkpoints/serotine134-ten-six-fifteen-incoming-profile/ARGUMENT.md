# Three actual incoming Ten ports

The source provides three necessary incoming profiles on a supplied SAME canonical row of orbit 196. Every endpoint assumes only positive time, width at least five, canonicality of the supplied row, and its stated three-column prefix. All three return a nongrowing canonical predecessor at time k-1 with exactly the original width W. These are necessary covers, not existence or occurrence claims.

| Supplied prefix | Predecessor prefix | Low cuts 0,1,2,3 | Reflected cuts W,W-1,W-2,W-3 |
|---|---|---|---|
| [10,6,0] | [5,3,0] | [0,0,0,0] | [0,0,0,0] |
| [10,15,0] | [5,7,10] | [0,0,0,1] | [0,0,1,0] |
| [10,15,9] | [5,7,9+5*a], a<=1 | [0,0,0,a] | [0,0,1,1] |

## The actual row and its width

Each public proof invokes the literal accepted private actual_predecessor adapter once. That adapter obtains a canonical predecessor at time k-1, derives admissibility using Foundation, and transports every output column to the caller's supplied canonical d using canonical value injectivity. It returns a predecessor width L with L>=4 and nextWidth=L or L+1 as appropriate.

The proof then excludes growth on that very predecessor. Nongrowth implies L=W. The equality is deliberately oriented as W=L before substitution, so the supplied width W is retained. All eight predecessor fields survive: canonicality, admissibility, terminal carry, next width, the full all-column join, prefix, low cuts, and reflected cuts. No clock or row is selected independently of this canonical predecessor.

## Why growth is impossible

For a growing output whose outer column is ten, the accepted GrowingHead arithmetic forces old outer column nine, first low cut zero, and first reflected cut one. The second output is therefore the old second column modulo ten, because the delayed outer summand is (9+1)%10=0. It cannot equal fifteen.

For the remaining second-six case, the SAME first reflected cut gives the transition
1=(oldsecond+reflected2)/10, where reflected2 is a bit. Together with oldsecond%10=6 and oldsecond<=18, this forces oldsecond=16. This is the only new scalar lemma.

The third growing emission has delayed summand (16+reflected2)%10. The same reflected2 bit from the quotient is retained; its values zero and one give six and seven respectively. The other emission summand is a natural-number remainder and is nonnegative. Thus the third output cannot be zero. The proof uses explicit bit cases and numeral reduction, preserving this carry correlation.

## Exact nongrowing arithmetic reuse

The first cell in every case is the accepted generic ng_zero_zero at output ten, giving old outer five and both next cuts zero.

For [10,6,0], the same generic lemma at outputs six and zero gives old columns three and zero and zero cuts.

For [10,15,0], the generic output-fifteen cell gives old second seven, low2=0 and reflected2=1. The accepted ng_zero_one_small at u=0 then gives old third ten, low3=1 and reflected3=0.

For [10,15,9], the first two cells are the same. The accepted ng_0_1_9 gives old third 9+5*a and reflected3=1. Here a is the actual low3 carry, bounded by Foundation. Both x=9/a=0 and x=14/a=1 are retained, including the x=9 wrap corner.

Twelve complete private donor declarations are byte-identical to accepted TenNineOne, corrected SixteenNineSmall, and FiveNineSmall sources. Their exact source hashes match the saved original six-module acceptance at 7ce6e2e17793f15f1c777912b0c4e311064ef086. No accepted public theorem body is copied. The new module imports only Foundation; it does not require portable donor objects. No pending 24a1 helper is used.

## API and evidence boundaries

The literal imported audit contains all three complete public types and applies all nine callers in order: k, W, d, hk, hcanon, hW, h0, h1, h2. Both raw and trimmed source/audit type bytes match exactly. Axiom prints are inside the source namespace and fully qualified in the imported audit.

The new second-six scalar diagnostic was executed once: 38 assignments, two antecedents, zero failures. The recorded author checker performs 88 static source, exact-copy, API, assembly, saved-source-acceptance, and scope checks. Its reproducibility check only rechecks those static inputs; it does not rerun the scalar diagnostic or any old proof. Neither check establishes Lean acceptance.

Root supplied the initial direction and bounded ownership search. R126 supplied a separate symbolic check of the growth exclusions. R134 assembled and authored this Lean source and its audit. Independent source review and native acceptance are pending. The fixed native cohort and frozen archive preparation are unchanged; no original endpoint, binary, validator, intake, native command, or ref action was performed.

The upstream OneSevenSix port has exactly the residual bit pairs (b,c)=(0,0),(1,0),(1,1), corresponding to these three supplied prefixes. This packet does not claim a composed upstream theorem or supply its future positive-time guard.
