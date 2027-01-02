# No universal monotone head-indexed additive folded-symbol barrier

This obstruction applies to a proposed forward safety potential on original folded numerals of form
  W(h, q_1 ... q_(m-1), c) = b(h,c) + sum_{i=1}^{m-1} w_h(q_i),
where h=q_0 in1..18 is the outer ordinary raw sum, m>=1 is the ordinary pair count, and c is either absent (even width) or the true doubled center digit (0,2,...,18). Weights and offsets are arbitrary real numbers, including negative ones. Assume:
1. W is nondecreasing on EVERY original reverse-add transition on such numerals (not only on a preselected safe subset).
2. W<=0 on EVERY actual palindrome of width>=2.
Then W cannot be positive on any such numeral. In particular this whole head-indexed single-symbol additive monotone template cannot give a positive finite-seed safety certificate. More general local-pattern/nonlocal potentials, selective transitions, or macro-time invariants are not excluded.

## Palindrome restrictions
For every even h in2..18 and any legal c, there is a width2 or width3 actual palindrome with head h and center c. Its W is b(h,c), so b(h,c)<=0. For every even q in0..18, the folded row h q^k with the same c is realized by a palindrome (use equal digits for each pair). Thus b(h,c)+k w_h(q)<=0 for every k, implying w_h(q)<=0.

## Actual arbitrary-length uniform interior rows
The true folded head graph has F edges h->2h or2h+1 for h<=8, F h=9->18; G h>=10->h-9 and G h=9->10. These correspond to choosing the high carry into the outer ordinary pair consistently with the chosen actual overflow g. Fix any such head edge h->H. The low boundary carry is0, the high overflow g is0 or1, and the selected initial outer column gives a physical inner cut (l,hcarry) and (if G) an emitted previous high digit.

At a general ordinary pair q, a cut (l,hcarry) may go to (l',hcarry') exactly if both
  u=q+l-10l', v=q+hcarry'-10hcarry
are in0..9. Starting from ANY cut, we can physically reach matched00 in at most2 columns: if hcarry=0 choose q0,hcarry'=0; if hcarry=1 choose q10,hcarry'=0 giving10, then q0 to00. Similarly reach matched11 in at most2 columns: if hcarry=1 choose q10,hcarry'=1; if hcarry=0 choose q0,hcarry'=1 giving01, then q10 to11. These are literal checks of the two digit equations, not abstract independent carry assumptions.

For a chosen uniform ordinary q in0..18, use matched00 if q<=9, matched11 if q>=10. Every copy of q preserves this cut and emits equal low/high digits q (matched00) or q-9 (matched11). Insert arbitrarily many copies after the finite connector. End with the true EVEN center cut, which is legal because l=hcarry. Any list of raw pair sums with nonzero outer sum has an actual original digit-pair realization; the checked carry walk and true terminal condition then force its actual reverse-add outputs.

In F each repeated column produces ordinary q'=s(q), where
  s(q)=2q for q<=9, and 2q-18 for q>=10.
In G, a repeated column after the first produces the same q' because it is paired with the previous high emission; the first column and any preceding connector contribute only a bounded cap. The new true odd center is just the last high emitted digit, fixed as length varies. All s(q) are even. Thus for every k there are actual source/target rows with the chosen head edge, a uniform q stock of length k+O(1), and a uniform s(q) image stock of length k+O(1), with caps independent of k. Monotonicity of W forces
  w_h(q)<=w_H(s(q))
by taking arbitrarily large k. This holds for every head edge and every q, regardless whether the repeated stock actually occurs on a selected single orbit.

## Collapse of all weights and finite head argument
Every h has a path of at most2 head edges to an even head: odd h<=7 choose F with high incoming0; odd h=9 choose F to18; odd h>=11 choose G; even h<=8 choose F to2h; even h>=10 choose G to an odd head and then one of the preceding choices. The inequality above maps any q to an even s(q) after one edge and preserves evenness thereafter. At the final even head the palindrome restrictions imply its weight at this even symbol is nonpositive. Therefore w_h(q)<=0 for ALL h,q.

Every ACTUAL head trajectory visits an even head in at most4 clocks starting from any odd one: odd-to-odd edges are only F h<=7 with incoming high bit1, giving h'=2h+1. The longest such chain is 1->3->7->15; from15 the next G gives6 even. At odd h=9 either actual choice gives an even head, and odd h>=11 must grow to even. At any even head, its offset is nonpositive and all its weights are now nonpositive, so W<=0. If W was positive at an earlier state this contradicts assumed universal monotonicity along the actual original orbit (which stays width>=2).

This is an analytic no-go for the specified additive potential form, not a general no-Lychrel theorem. No numerical optimization or Lean certificate is needed for the proof.