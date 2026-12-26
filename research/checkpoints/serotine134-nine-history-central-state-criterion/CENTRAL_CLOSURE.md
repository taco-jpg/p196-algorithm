# Exact finite-state criterion for 9 incoming 和 9 future steps

Status: symbolic mathematical derivation with executable JavaScript support; no Lean theorem or native acceptance is claimed. The bounded search described separately is incomplete.

## Widths 和 the state at a paired cut

Fix 18 outer-carry bits `g_0,...,g_17`. The first 9 incoming bits may be chosen freely; the last 9 are `[0,1,0,1,0,0,1,0,0]`. Put `G_t=sum_(s<t) g_s`. For an oldest width `L_0=2m+ε`, with `ε∈{0,1}`, every later width is `L_t=2m+ε+G_t`.

At a paired outer cut `i<m`, retain for every transition time `t<18`:

| State value | Exact meaning |
| --- | --- |
| `a_t` | carry into column `i`: `c_t(i)` |
| `b_t` | carry at the reflected cut: `c_t(L_t-i)` |
| `v_t`, when `g_t=1` | previous outer folded column `p_t(i-1)` |
| `ρ_9` | sum of the already scanned Q half-columns modulo 9 |
| `R_11` | possible initial-numeral residues modulo 11 from digit-pair splits |
| 9 high-column flags | whether each future row at times 9 through 17 already contains a column above 9 |

Also retain the initial width parity, the current column parity, 和 prefix position capped at 11. Only the first 11 outer column vectors are needed for the finite short-width prelude. After that, histories can be merged only when the entire carry/previous-column/residue/flag state agrees.

Initially all `a_t=0`, all `b_t=g_t`. All columns at the first outer layer must be positive. Relevant carries are bits by the accepted Foundation `DecimalDigits.carry_bounded`.

## One inward transition

Choose the next oldest folded column `x_0∈0..18` 和 the new reflected carries `y_t∈{0,1}`. The remaining time-column values `x_1,...,x_18` are determined successively.

At every time require
`floor((x_t+y_t)/10)=b_t`,
then set
`a'_t=floor((x_t+a_t)/10)`, `b'_t=y_t`, 和 `v'_t=x_t`.

For nongrowth,
`x_(t+1)=(x_t+a_t)%10+(x_t+y_t)%10`.

For growth at a positive outer position,
`x_(t+1)=(x_t+a_t)%10+(v_t+b_t)%10`.

At the first outer position, growth instead gives `x_(t+1)=x_t%10+1`; the appended carry is 1. This separate boundary case is essential.

The implementation checks the retained Q prefix at times 9/columns 0..10, the seven head pairs at columns 0/1, 和 the upper-sixth cut through `b_9(6)=1`. Every scanned terminal-row column at time 18 must be at most 9. The high flags record the requested absence of an earlier wholly-low future row.

These equations retain both inner carry choices. In particular, a growth transition can produce the same output prefix for different inner carries. If the last retained input column is not 9, its carry quotient is unchanged when the inner bit switches 0/1, so the output prefix can be identical while the eventual center condition differs. A single saved history per output prefix is therefore an existential projection, not a complete representation of all central closures.

## Center closure: one or ten initial choices

After exactly `m=floor(L_0/2)` paired layers, the residual folded rows have lengths
`r_t=ε+G_t`.

The oldest residual row is either empty when `ε=0`, or one even column `[0],[2],...,[18]` when `ε=1`. Consequently there is ONE even-width starting case or TEN odd-width starting cases. Later residual rows do not need independent enumeration.

Let the current residual row be `u_t`. Compute its output digits `d` beginning with carry `a_t`, 和 require the final carry to equal `b_t`.

- Nongrowth: the next residual is `d_j+d_(r_t-1-j)`.
- Growth: append the ghost digit `(v_t+b_t)%10` to `d`, obtaining `e`; the next residual is `e_j+e_(r_t-j)`.

The ghost is an existing reflected output digit, not the global appended 1. It follows from `p_t(m+r_t)=p_t(m-1)=v_t`. The formula assumes `m>0`. For `m=0`, the global appended carry 1 must be used instead. The present 11-column Q condition excludes `m=0`: an oldest positive width at most 1 can reach width at most 10 after 9 steps.

If `r_t=0`, the internal carry condition requires `a_t=b_t`. Nongrowth leaves an empty center; growth creates the singleton `[2*((v_t+b_t)%10)]`. If `r_t=1`, growth creates the equal pair `d_0+ghost`. Both center parities are thus retained.

Each residual is checked for bounds, symmetry, 和 an even central column when its length is odd. Its successor is uniquely computed. In the displayed clock there are 6 growth steps in total, so the residual strip has at most 7 columns. Across all possible incoming clocks there are at most 12 growth steps, so at most 13 residual columns.

The independent algebra cross-check by incoming_repair_gate confirmed the shifted ghost 和 the empty/singleton cases. The accepted Foundation source at `57f92f54cea7b533ec6e1656e6be9165a8e10431` contains the related `FoldedDecimal.folded_emission_overflow`, `folded_delay_update`, `even_center_overflow`, `odd_center_overflow`, 和 `odd_center_no_overflow` APIs. The generalized strip statement remains unformalized.

## Residues 和 the exact acceptance conditions

For a symmetric folded row, the represented numeral's digit sum is the sum of its paired half-columns plus half its central column, if present. Thus the Q residue condition is
`ρ_9 + halfSum(u_9) = 5 (mod 9)`.

To retain a zero-modulo-11 initial numeral, choose digit splits `lo+hi=x_0`, each digit in `0..9`, with the outermost high digit positive. At column parity `i mod2`, the contribution is:

- oldest width even: `(-1)^i*(lo-hi)`;
- oldest width odd: `(-1)^i*x_0`.

The finite bitmask `R_11` retains every possible residue, rather than selecting one split prematurely. At closure, add the odd-center contribution `(-1)^m*u_0[0]/2`, if present, 和 require residue 0 to be possible.

All residual terminal-row columns must be at most 9. Each earlier future row must have a column above 9 either in its scanned exterior or residual center. Any retained prefix positions that overlap the central strip in the short-width regime are checked against the reconstructed row explicitly.

The implementation does not claim first palindrome at time 19. Excluding every earlier numerical palindrome is stronger than excluding earlier wholly-low folded rows. If that stronger property is later required, retain the accepted BadWord alternatives for each earlier row 和 an asymmetric initial digit realization as additional finite predicates. Nor does a zero-modulo-11 realization prove occurrence on the original 196 orbit.

## Why the criterion is exact

Necessity follows by cutting any actual admissible 18-step folded history into symmetric outer pairs 和 its center. The actual carries, columns, digit splits, 和 high-column witnesses satisfy every transition 和 closure test.

For sufficiency, reconstruct each full row from its chosen outer columns, computed residual, 和 reflected outer columns. The forward carry recurrence on the left exterior, reverse carry equations on the right exterior, 和 center exit-carry equality agree at both cuts. Consequently the global outer carry is the selected `g_t`. The next folded row agrees on the outer positions by the one-column transition, on the center by the closure rule, 和 on the other side by symmetry. Bounds, positivity, 和 center parity give admissibility. The residue mask supplies a canonical initial digit split if its final acceptance condition holds.

This establishes a mathematical equivalence between satisfying the stated whole-row conditions 和 an accepting path of the finite-state model. It has not been formalized or kernel checked. The current code's observed run used only small safe-integer indices; arbitrary-width claims refer to the mathematical finite-state model, not an unbounded JavaScript execution.

For a fixed clock, the state alphabet is finite: 36 carry bits, at most 12 previous growth-column values, finite prefix/parity state, residues, 和 finitely many high flags. Projecting its accepted paths to their lengths gives an ultimately periodic width language. This is an existence characterization; its state space can still be too large for direct enumeration.

## Constructive zero-compatible closure

Suppose a reachable boundary beyond the retained prefix satisfies:

- every `a_t=b_t=0`;
- `v_t%10=0` at every growth step;
- accumulated Q half-residue `ρ_9=5`;
- initial residue mask contains 0;
- all nine required nonlow flags are already set.

Choose an empty oldest center for even width or central 0 for odd width. Every later residual is entirely zero: internal carries remain 0 和 every growth ghost is 0. This is an explicit accepting central completion.

An additional paired layer with all 19 time-column values 0 和 all new reflected carries 0 is valid. It leaves the residues 和 high flags unchanged; previous growth columns become 0. The all-zero center accepts both resulting column parities. Thus one reached zero-compatible boundary gives completions at oldest widths `L_0+2k` for every `k≥0`, with the same incoming/future clock, Q prefix, cuts, residue constraints, 和 terminal conditions. This is a conditional constructive extension, not a claim that such a boundary has been reached.

Four synthetic closure checks passed before the runtime reset: both oldest-width parities 和 previous growth values 0/10. Their states were synthetic; no reachability was inferred.

## Concrete fixed-collar obstruction 和 bounded search

The preserved input collar combines the displayed 9-incoming prefix history with the retained published future collar. It is one clock/history choice. Its 32 distinct cut-11 carry vectors become 64 states after both oldest-width parities are retained. The Q half-residue at that cut is 2, so an eventual zero center must still gain residue 3 modulo 9.

An immediate all-zero next reflected-carry vector is impossible for that collar. The executed local check considered 32 carry vectors times 19 possible oldest columns: 608 assignments, zero successes. This is a one-column obstruction only.

The bounded exact state search kept all distinct carry/previous-column/residue/parity states, without beam pruning. It reached the explicit 10,000-state cap after 144 full state expansions, 162,615 partial transition states, 和 9,937 generated edges. The greatest scanned layer was 13. No zero-compatible state was found before the cap; no exhaustion conclusion follows.

The run returned those statistics before the global V8 reset. Its unsaved 10,000-node frontier was lost. A later metadata-only count was interrupted 和 remains UNKNOWN. The source was reconstructed from the submitted code cells, matching the retained 8,089-character count. No completed search was rerun. These limitations are explicit in `OBSERVED_BOUNDED_RUN.json`.

No width30–32 census, 586-node inverse graph search, full Lean graph replay, original endpoint access, or native-gate change occurred here.

## Focused next obligation

A useful continuation is a proved separating invariant, or a more efficient exact reachability procedure, on the retained carry-state vectors. A complete proof for all incoming clocks would additionally need all 512 incoming clock words 和 all compatible prefix histories; the present fixed-collar run cannot substitute for that union.

For an actual196 consequence, an independent theorem must select the same row/time/clock branch from the original orbit. Neither a finite-state completion nor its absence for one collar supplies that missing attachment. The accepted Eight witness remains a concrete counterexample to overly broad history/residue exclusions, not an actual196 membership theorem.

## Explicit proof of the immediate zero-right obstruction

The 608-case local observation has a small scalar explanation. Require every next reflected carry `y_t=0`. Then the current right carry is necessarily `b_t=floor(x_t/10)`; all nominally free growth-cut bits are determined by the time-column values.

The initial fixed right carry `b_0=1` restricts `x_0` to 10..18. Applying the recorded left carries 和 previous growth columns successively leaves:

| Last applied fixed right-carry constraint | Surviving oldest-column values |
| --- | --- |
| time 0 | 10,11,12,13,14,15,16,17,18 |
| time 2 | 10,11,12,13,15,16,17,18 |
| time 3 | 10,11,15 |
| time 5 | 11,15 |
| time 10 | 15 |
| time 13 | none |

For the final candidate `x_0=15`, the forced columns through time 13 are
`[15,11,3,6,13,10,1,2,2,5,11,2,4,5]`.
But the fixed cut requires `b_13=1`, whereas `floor(5/10)=0`. Hence all-zero right carries cannot be entered in a single inward layer from this collar. The conclusion is specific to the preserved collar; it does not exclude longer transitions through nonzero cut states.

There is also a general necessary condition for entering a fully zero carry state in one layer. If `a'_t=b'_t=0`, then `x_t+a_t<10`, so `x_t≤9`, 和 the reverse transition with `b'_t=0` gives `b_t=floor(x_t/10)=0`. Therefore the immediately preceding state must already have an all-zero right-carry vector. Reaching such a vector is a useful coarser target for a future exact search, but it is not sufficient for a zero-compatible closure by itself. The interrupted count of such states in the lost frontier remains UNKNOWN.
