# Alternating-low stock-free birth with exact GF/GG partition (2027-01-01)

Status: unrestricted paper construction, executed original integer controls, not a Lean kernel result or an all-time witness. Original definitions untouched. Read affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-literal-stock-contact-20270101/README.md (072ffe931a70b768ddd79cd2981005aa83385034), nonuniform-alternating-packet-contact-20270101/README.md (30d17fcd813c5b848c12db9bc0f1f7fb727170ee), and original Foundations/LychrelDigitSums.lean (8a865176625283648a8a20dd2411ed77670eb0a2). Recent main-repository commit search returned 245a0c12ac284e842bd59fbc8483794d942c5fe8, b10109fd64eddc77c263393eb0611c52e05b7017, dbaeb2b91d182a838c5ca0a62d3b96b3dfe2a854, 30c8711c07c189716ca7d0a0cf5664434148d62f and others. No existence proof established here. Repository-wide novelty not certified.

## Constructive theorem: stock-free alternating interior -> complementary chamber -> positive stock

Use folded notation [q; c] with actual center digit c or even width if absent. Choose integers
- 2 <= A <= 9,
- 10 <= B <= A+8,
- B-A <= C <= 8,
- r >= 1, r congruent to C+A-B modulo 2.

Set a=A+9, b=B+9-A, p=C+A-B. Equivalently a in 11..18, b in 10..17, a+b>=28, 0<=p<=17-b. Let v be the length-r alternating word p,9-p,p,9-p,...; put c=(9-v_last)/2. Parity implies v_last odd and c an integer in 0..4. Both high cap entries and all low interior entries are physically admissible. ANY actual digit split of [a,b,v;c] works; first raw a>9 forces nonzero leading digit.

The following are exact original physical transitions:
 
  [a,b,v;c] --G--> [A,B,C,9^r;even].

The next clock has precisely these two disjoint regimes:

  A<=8: --F--> [2A+1,2B-20,2C+1,18^r;even].
  A=9:  --G--> [10,B-10,B+C-9,C+9,18^(r-1);9].

Thus initial width 2r+5 grows to 2r+6 and then either stays there or increases to 2r+7. Literal centered-nine stock lengths of these three actual numerals are respectively 0,0,2r in GF and 0,0,2r-1 in GG. All three are nonpalindromic for every allowed r, including r=1. No arbitrary padding, virtual reversal, or choice of new split is used at either physical edge.

## Proof (unrestricted)

Read raw columns units first. At first clock, outer a and b set carry1; low emissions a-10,b-9. First interior p<=7 resets carry0 and emits p+1. All later interior columns have zero carry, including possible 9 symbols, and emit their raw values. The actual center emits 2c=9-v_last and resets carry0. Traversal outward across the same low interior emits each raw symbol unchanged. Then b emits b-10 and sets carry1; a emits a-9, carry1, and the genuine leading1 is appended.

Pair output from actual ends. First pair is a-10+1=A; second b-9+a-9=B; third p+1+b-10=C. Every subsequent pair combines consecutive complementary v symbols, or v_last and the actual emitted center, so has sum9. This proves the first displayed row including the innermost pair; the output width is even. This also explains why parity of p and r is necessary in this specific alternating-low construction.

Second clock: at low outer A the carry is0, digit A. B sets carry1 and emits B-10. C resets carry0 and emits C+1. All 2r center raw9 columns preserve carry0 and emit literal9. On outward side C emits C, B emits B-10 and sets carry1. A emits A+1 with carry0 if A<=8, or emits0 and carry1 if A=9. These are exhaustive, disjoint physical cases. In F, same-width folding immediately gives the stated three cap sums; in G, shifted folding gives 1+A=10, B-10+0, C+1+B-10, 9+C, followed by r-1 pairs18 and actual center9. There are exactly 2r literal centered nines in F: the outward C digit is <=8. In G the centered interval of 2r-1 nines cannot extend since that same C is <=8 on the high side. No center exception is hidden at r=1.

Safety: initial v contains an odd raw pair (r>=2 contains both parities; r=1 forces p odd). The first output contains raw9. Second output F contains odd outer sum 2A+1; second output G has actual leading1 and units9. Each is an actual nonpalindromicity witness. Initial center c<=4, and the intermediate even center pair has raw9, so both states have zero literal centered-nine stock.

## Explicit inverse selector for the target chamber

The equations a=A+9,b=B+9-A,p=C+A-B are unique in this construction. Hence for every triple in the stated region and every parity-compatible rank r, a stock-free odd source with the prescribed alternating interior can be constructed directly. The region contains 120 distinct cap triples, including both width branches. In particular [16,16,1,(8,1)^k;4] for k>=0 goes through [7,14,8,9^(2k+1);even] to [15,8,17,18^(2k+1);even]. It has arbitrarily large new stock, starting from a literal stock-free state. The construction is not merely a large stock retained from its starting state.

## Executed verification and limitations

audit.py (commit 975ce86b6e3bfae5ddc94471706ab9b4a7061451) executed locally using exact Python integer addition and reversal, with independently chosen physical splits. All 120 caps; 2880 parameter/split controls (2016 GF, 864 GG; 150 at r=1; 864 p=0); 5760 original integer transitions passed with exact folded outputs, actual widths, centered stock and nonpalindromicity. These tests are not a proof by bounded enumeration; they support the algebraic argument above. No local lean/lake executable found; no kernel certification claimed. Serotine not used, no agents displaced.

Next decisive obligation: reach one of these stock-free alternating-low chambers from the actual sparse-factor bridge or another known physical forward family, with a strictly growing resource and all intervening clocks safe, then return to it from its positive-stock output. The inverse selector cannot be used to replace an actual orbit state unless same-next equality is independently established. This result supplies the missing large-stock birth edge, not the missing recurrent entry or closure. DecimalLychrelExistence remains open.
