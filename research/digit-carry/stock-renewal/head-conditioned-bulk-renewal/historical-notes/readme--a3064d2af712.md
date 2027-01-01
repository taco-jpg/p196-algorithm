# Exact head-conditioned bulk dynamics and parameter-uniform physical renewal

2026-12-31 Pacific. **No decimal existence proof; exact arithmetic and exhaustive finite computation, not a Lean kernel replay.** The original definitions are unchanged.

## Motivation and scope

Unlike imposing arbitrary independent F/G or a preset alternating calendar, retain the exact outer raw coefficient a and allow both possible incoming high carry bits b. This incorporates the physical leading carry condition but still overapproximates the correlation of b with the true center. Couple it to a cyclic p-periodic interior body. This is a new reservoir-selection criterion, not a complete finite-number invariant.

For the real positive outer coefficient a in 1..18 and incoming high bit b, the exact transition is

    g = [a+b >= 10]
    a' = 2*a+b if g=0; otherwise a+1-10*floor(a/10).

This follows by the outer digit formulas in [the original foundations](../../../lean/P196/Foundations/LychrelDigitSums.lean). A periodic body containing a non-nine symbol has unique cyclic low/high carry sequences: a coefficient below nine resets the outgoing carry to zero; one above nine resets it to one. Normalize in both directions; the cyclic images are F[i]=L[i]+H[i] and G[i]=L[i]+H[i-1], indices modulo p. These match the original ordinary-column emits, excluding the physical terminal extra.

A body supplies a sufficient witness against both original BadWord clauses when some coefficient is >9 and some is outside {0,11}. This is not necessary for a whole word to be safe.

## Greatest fixed point and complete p<=6 outcome

For each profile store an 18-bit mask of allowed outer coefficients. Initially all 18 bits are set precisely for safe profiles. Remove (q,a) if either b=0 or b=1 leads to a missing successor. Repeat until unchanged. Any forward-closed safe subset is retained at every deletion by induction, so the terminating set is the greatest such subset. Rotation commutes with F/G and preserves the masks. The implementation uses monotone in-place deletion; the fixed point is independent of traversal order.

    g++ -O3 -std=c++17 head_clock_periods.cpp -o head
    for p in 3 4 5 6; do ./head "$p" > head"$p".txt; done
    python3 recurrent_head.py head6.txt

Counts before rotation quotient: p3=990, p4=18, p5=18, p6=230550 live (profile,outer) states. For p4/5 only constant 18 remains. For p3 there are the 18 chiral rotation classes and constant18. At p6 there are 12946 primitive-six rotation classes in addition to the period-three and constant classes. This is substantially larger than the arbitrary-clock robust set.

The complete rotation-quotient p6 graph has 38602 vertices and 50821 distinct directed edges. It has 38406 SCCs; its only cyclic SCCs have sizes 180 and 18 and contain only lower-period profiles. Both SCCs are closed. The primitive-six induced subgraph is acyclic. Define r(v)=1+max(r(w)) over all successors, taking r(w)=0 at lower-period states. The exact longest rank is six; the counts by rank 1..6 are 9406, 10266, 11656, 4508, 2316, 108. Consequently every surviving primitive-six body in this universally head-conditioned model loses its primitive period within at most six clocks, even under arbitrary allowed choices of the inner bit. The result does not exclude cyclic p6 bodies for more tightly correlated actual head clocks, higher periods, or physical regeneration from collars.

For comparison, independently executed all-calendar bounded-surplus (max suffix #G-#F <=3) pruning retains the ordinary chiral and constant classes at debt zero. At p6 it also has eight primitive-six rotation classes at debt three only; each maps to a chiral triple repeated twice on its forced F step. The families are rotations of (a,9,18-a,10+a,9,8-a) and its reflected ordering, a=0..3. This side calculation is not needed by the head-conditioned census.

## Parameter-uniform actual finite words

The additional physical search does not freely choose a clock or a center. A family is (L,B,R,c), representing q=L B^m R, with c absent or the true even doubled center 0..18. Require q[0]>0 and B contains a non-nine. Expand the symmetric raw row q ++ [c if present] ++ reverse(q), normalize every decimal column from carry zero, append the actual final carry if positive, fold actual output digit pairs, and use the actual doubled middle digit if odd. This is precisely the numeric folded update of original reverse-and-add.

Uniformity proof for m>=4: every full copy of B resets the low and high carry to the same periodic boundary bits irrespective of external inlet. In the middle copies both bits are periodic; on G the delay at their first cell comes from the preceding full copy's last high digit, which is also periodic because its high inlet is reset by the next copy. Thus the middle m-2 copies emit B'^(m-2). The exterior including the first copy and center collar including the last copy emit fixed prefix and suffix, since their carry inputs and actual growth bit are independent of m. The parity and physical terminal are also independent of m (only 2*|B| digits were inserted for each copy). Extract these fixed collars by evaluating m=4. Move any whole adjacent copies of B' out of the collars into the symbolic exponent, yielding an exact affine update m'=m+delta. Evaluating m=5 is an additional implementation check, not the proof of uniformity.

A repeated (L,B,R,c) with positive clock period and nonnegative cumulative delta, all intermediate B safe, would certify a genuine infinite family: choose initial m large enough that each intermediate m is >=4, then induct across periods. Take the ordinary integer produced by the first step from a decimal realization of the first folded word; every iterate of that integer is nonpalindromic by the original BadWord equivalence. Such a return was not found.

    g++ -O3 -std=c++17 physical_renewal.cpp -o physical
    python3 - <<'PY'
    import random
    a=open("head6.txt").read().splitlines()
    s=[x for x in a if x.startswith(("1 ","3 "))]
    b=[x for x in a if x.startswith("6 ")]
    s+=random.Random(196).sample(b,min(500,len(b)))
    open("physical_roots_sample.txt","w").write("\n".join(s)+"\n")
    PY
    ./physical physical_roots_sample.txt 50 120

Exact sample output:

    roots=537 starts=5907 capstop=0 unsafe=0 negative=0 limit=5907 max_steps=50 returns=0

All allowed rotations whose leading coefficient was in their own outer mask and all eleven physical center choices were tested. Each surviving finite prefix is parameter-uniform, not a claim about every repetition count through unbounded time. The full sweep (80 steps, cap 160) exceeded the execution budget and is undecided. No actual finite seed, original accepted all-time checker input or new Lean kernel verification was obtained. No extra branch created.
