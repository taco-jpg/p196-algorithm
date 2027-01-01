# Physical head/centre gap-monoid safety game

2026-12-31 Pacific. **OPEN: no nonempty invariant and no decimal Lychrel witness.** Paper derivation and executable finite quotient diagnostics; not Lean-kernel verified. This route concerns a forward safety game with a simultaneous physical head and true centre, separated by a regular unbounded gap. It is not a finite orbit scan or a proof that any actual seed terminates.

Original target: Lychrel196.DecimalLychrelExistence, lean/P196/Foundations/LychrelDigitSums.lean (unchanged). Reviewed current commits through 11220fcb0ec71b112e02d79357b50675ccfc1188, including the strict GF inclusion and subset simulation endpoints 5743309de1e07a261a4ac190ea79a35016cea1c7 and 18bdd33d34f10365ad552e173c96223b12ba219a. Unlike strict GF, the following uses both physical growth bits at every ordinary clock, not a prescribed calendar. Serotine join was denied with AGENT_LIMIT; no private milestone was posted.

## Exact physical relation
For canonical input of width 2m+p, q=(q0,...,q(m-1)) is the outside-in sum of paired digits; optional d is the true centre digit (not twice the digit). q0>0. The current number's digit sum is sum(q)+d (omit d for even width). At a paired-column cut let (l,h,z) be incoming low carry, outgoing high carry, and previous normalized high digit (z=0 unused on F). Guess actual growth g in {0,1}; start at (0,g,g). For source coefficient x and guessed inward high carry h' in {0,1}, retain exactly when floor((x+h')/10)=h. Set
  l'=floor((x+l)/10), lo=(x+l)%10, hi=(x+h')%10.
  F: emit lo+hi, transition (l',h',0).
  G: emit lo+z, transition (l',h',hi).
Even source accepts iff l=h at the terminal, and G produces centre z. Odd source accepts iff floor((2d+l)/10)=h; F produces centre (2d+l)%10 and G appends the pair (2d+l)%10+z. These are the complete ordinary schoolbook carry equations, with actual leading carry and true centre; thus the unique accepting full path computes the canonical target fold.

In the existing palindrome-predecessor criterion, F is bad exactly if every q and doubled centre coefficient is at most 9, and G is bad exactly if every such coefficient belongs to {0,11}. Use these tests only with a complete accepted physical path. The nonempty invariant test below needs only this *successor* safety property; any accepted actual positive source yields a safe positive seed by taking its first successor, avoiding any assumption about the source's digit split.

Split q=H U C with fixed nonempty H,C lengths and |U|>=K. The gap U is unbounded. On G from an odd source there is one new folded pair at the true centre. To keep |C| fixed, append the first emitted coefficient from the old centre window to the output gap; on all other clocks the gap length stays unchanged. Hence |U|>=K is an inductive width guard, not a padding convention.

Gap alphabet categories: 0={0}, 1={11}, 2={1,...,9}, 3={10,12,...,18}. Exact gap summaries tried: presence mask; component counts saturated at 2; order of first appearances of the four categories. Each is a finite monoid. For each g and start physical state, compute the exact set of product paths (end state,input summary,output summary), accepting all lengths >=K. Initialize the product frontier with exactly K steps then saturate by reachability, without any maximum gap length. Concatenate the head walk, exact gap path, and centre/terminal walk. For every abstract class remove it if there is a complete bad path or if any successor class has already been removed. A nonempty closed class would be a realizable all-time invariant. Empty greatest fixed point means failure of this abstraction only: successor paths at different clocks may be realized by different gap words.

## Charge sharpening
For a gap path, its output sum modulo 9 is exactly twice its input sum plus
  l_start-l_end + h_end-h_start + z_start-z_end.
This follows by subtracting 2x from each emitted coefficient modulo 9; all terms telescope, with z=0 on F. Residue-zero full digit mass is preserved by the actual operation, so the required input gap charge is determined by H,C,d and no second output-residue register is needed.

Odd width additionally has n modulo 11 = alt(q ++ [d]), where alt starts with + at the outside; even source always yields a multiple of 11. After a divisible-by-11 source that residue is preserved. Thus for odd sources retain gap paths only when
  alt(H) + (-1)^|H| alt(U) + (-1)^(|H|+|U|) alt(C ++ [d]) = 0 mod 11.
For even source the q profile does not determine n mod 11; leave the source unrestricted. This is sound because an even-width source always gives a multiple of 11, including at even-to-odd growth. The dual-charge engine stores gap length parity and alternating sum, not an artificial centre sign.

## Computed results
All tests use exact integer arithmetic. No actual nonempty fixed point.

| Head | Centre | Minimum gap | Summary | Residues | Initial safe classes | Last round | Remaining |
|---:|---:|---:|---|---|---:|---:|---:|
|1|1|1|presence|none|54798|8|0|
|1|1|1|counts capped at 2|none|296608|9|0|
|1|1|1|first appearance order|none|238592|8|0|
|1|1|4|first appearance order|none|238592|8|0|
|1|1|16|first appearance order|none|238592|8|0|
|1|1|1|presence|9=0|51938|7|0|
|1|1|1|presence|9=0 and odd 11=0|46028|7|0|
|2|1|4|presence|9=0 and odd 11=0|884167|10|0|
|1|2|4|presence|9=0 and odd 11=0|884710|9|0|

Dual charge (2,1,K=4) surviving counts: 884167,724223,559146,335144,166656,59063,19979,3090,414,2,0. The last two classes have H=(2,3), U=0^m, (C,d)=((6),7) with odd m and ((7),6) with even m, m>=4. Both charge constraints hold exactly. The corresponding actual zero corridors survive longer than the abstract rank in sample computations (including m=4,5,20,21,100,101 through 25 clocks). The observation is not a recurrent macro: the original long zero run shrinks, while active exterior/centre caps grow. It indicates the abstract counterexample can splice different gap words at successive steps. It does not show the family is safe for all time.

Independent Python audit: 77,438 actual numerical rows (all q lengths 1..3 with positive head and all true centres, plus 2,000 reproducible random rows up to 20 pairs). Compared both candidate growth bits, unique terminal-accepted path, actual integer reverse-and-add, palindrome criterion, global residue laws and all internal cut charge identities. PASS. This is finite numerical auditing, not Lean verification of the complete quotient or an all-time witness.

## Next mathematical bottleneck
Retain the lineage of a distinguished zero corridor or another replenishable mixed-stock interval through the gap transducer, rather than merely its counts or order. The final two zero-corridor classes are concrete starting families for a contact/renewal analysis; no contact regeneration has been established. The finite game is designed to test an unbounded regular gap condition without a fixed bulk period, but the tested summaries are too coarse.

Reproduction of the dual-charge variant:
  g++ -O3 -std=c++17 gap_charge_game.cpp -o /tmp/gap_charge_game
  /tmp/gap_charge_game 1 1 1
  /tmp/gap_charge_game 2 1 4
  /tmp/gap_charge_game 1 2 4
  python3 physical_audit.py

No changes to original definitions or verified Lean build; no new Lean theorem claimed.
