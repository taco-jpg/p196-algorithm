# Primitive spatial-period 4/5 true-center renewals and exterior compatibility

**2026-12-31 Pacific. PAPER / COMPUTED, not kernel-verified. Decimal Lychrel existence remains unresolved.** No original definitions changed. No finite seed or complete all-time return is asserted. Lean 4.19.0 was unavailable in this execution environment; Serotine registration returned AGENT_LIMIT. This lane is distinct from the existing period-3 robust chiral center and P34/p9 fixed-center searches: it first relaxes the all-calendar ring condition, constructs primitive p4 and p5 true-center cycles, and tests stationary and moving exterior joins.

## Original carry equations

For a raw periodic body q indexed in outer-to-center order, define l_i as incoming ascending carry, h_i as outgoing descending carry, and y_i=(q_i+h_(i+1)) mod 10. The non-9 coefficient in each period fixes each carry uniquely. The F emission is (q_i+l_i) mod 10 + y_i; G emission is (q_i+l_i) mod 10 + y_(i-1). At the actual head use l_0=0, h_0=g, and initial G delay 1; head q_0>0. At the actual paired endpoint, even center requires h=l, odd center v requires h=floor((v+l)/10) and v even in 0..18. F emits odd center 2*((v+l) mod 10). G even emits odd center 2*y_last, G odd emits an extra pair (v+l) mod 10+y_last and no center. These are the unchanged equations in lean/P196/FoldedCarryTransducer/Definitions.lean, blob 7742b0b922e0e2de96fa9fba46253f11d211bac2.

## Positive local construction: four genuine terminal cycles

Calendar FFFG repeated. Each row lists body W indexed relative to the actual paired endpoint (i=0), finite terminal collar at indices [-k,0), and true center coefficient (- means even). ASCII q=ord(ch)-48, so ':'=10, ';'=11, '<'=12, '='=13, '>'=14, '?'=15, '@'=16, 'A'=17, 'B'=18. Body is repeated to the left of the collar. The collar values in targets 2/3 below are likewise ASCII. Each transition has the unique local carries and genuine terminal parity/extra-pair rule. The paired endpoint advances by delta=1 exactly on G from an odd source. The update of the absolute body is the original F/G periodic update; expressing it relative to the new endpoint rotates the body by delta. Each phase has a body coefficient >9 and another coefficient outside {0,11}; hence at least one intact tile supplies safety for either clock.

```
target 0: W collar center
6<<6 - -
=55= - -
7;;7 - -
?33? - -
<969 - 12
49>9 - 4
:989 - 10
09B9 - 0
:88: - -
1AA1 - -
3??3 - -
7;;7 - -
>949 - 14
89:9 - 8
B909 - 18
@929 - 16

target 1:
8::8 - -
A11A - -
?33? - -
;77; - -
49>9 - 4
:989 - 10
09B9 - 0
29@9 - 2
<66< - -
5==5 - -
;77; - -
3??3 - -
69<9 - 6
>949 - 14
89:9 - 8
B909 - 18

target 2:
27<63 4 6
4?4=6 8 12
9::6= B 4
021>7 @ 10
236<7 8 -
46=4? A -
9=6:: ? -
07>12 < -

target 3:
@?<6; : -
><5>3 1 -
95<88 3 -
B;4A@ 6 -
@;6<? > 12
>3>5< : 6
988<5 0 14
B@A4; 2 8
```

Targets 0/1 have relative period 16, gain 2 pairs, absolute period 32, gain 4 pairs. Targets 2/3 have relative period 8, gain 1 pair, absolute period 40, gain 5 pairs. Each absolute period therefore gains a whole tile. These are parameter-uniform *local* constructions: prepend any actual exterior Walk with matching exact port, then arbitrarily many full body tiles, then the listed terminal collar and center. Non-9 periodic cells synchronize both carries, so all additional full tiles follow the identical ring transition; the terminal walk is unchanged. No exterior Walk returning after the full macro has been supplied.

Independent literal original integer arithmetic: 192 phase controls (each of the 48 rows, 2/3/11/53 repeated tiles, compatible physical head chosen to set g and incoming carry); true output width, actual center, periodic suffix and nonpalindrome all checked. Independent P34 exterior: 48 literal controls, all 12 phases at 3/4/11/53 tiles. These controls do not constitute a whole-orbit certificate.

## Stationary arbitrary-width predecessor obstruction

Adapted the independently preserved exact cyclic predecessor graph source f2f933a6bf248cb0d10a8a10bfd965b3395f9587 (original p3 targets). The new source is stationary_predecessor.js. The graph vertex is labelled by actual clock g. A temporal edge label is the cut port 20*l+10*h+d (d=0 on F); predecessor edges also carry 40*(q>0). For each right port (L,b,D) enumerate q=0..18, l=0,1 and d=0..9 when G; require L=floor((q+l)/10), h=floor((q+b)/10), and on G D=(q+b) mod 10. Output temporal coefficient is (q+l) mod 10 plus d on G or (q+b) mod 10 on F. This is the exact original local Transition/emit relation, not an assumed calendar at the physical head.

A genuine returning stationary exterior of width n gives a closed temporal path in the n-fold predecessor graph, including when its time period is any multiple of the target absolute period. Trimming to cyclic SCCs preserves such paths; support pruning preserves every closed path, and labelled strong bisimulation preserves its trace language. The initial head gate is exactly label 40+11*g, imposing q>0, l=0, h=g, and original G delay=1. A zero-width cap may be represented as width 1 by reclassifying a body cell. Testing the union of all spatial rotations permits that shift. Equality of successive quotients is checked by combined labelled strong bisimulation, not by counts alone. Thus once a fixed point is reached without a gated cyclic path, every further stationary predecessor width is excluded within this model. No temporal-period bound is imposed beyond being a multiple of the exact body calendar and phase return.

Target 0 and 1 independently: (states, edges) by depth 0..3 = (64,64), (74,88), (118,152), (200,296). Pre of depth 3 is bisimilar to depth 3 (raw 202/298, 15 support rounds), no head gate.

Target 2 and 3 independently: (40,40), (42,52), (84,136), (182,332), (244,445), (487,870), (776,1382), (1334,2406), (2390,4281), (3938,7135), (6751,12242). Pre of depth 10 bisimilar to depth 10 (raw 7755/15668, 43 support rounds), no head gate.

This excludes stationary periodic exterior attachments to these specific body/center profiles for all finite collar widths and temporal multiples. It is not a global impossibility theorem, nor an exclusion of moving cut attachments.

## Moving junction to actual P34/p9 exterior

Use the exact 12-row exterior from main 2fc9d0c703f444d666b487bfc129c7d5a1207022, with phase offset 1 so FFFG starts at t=0. A seam state (t,a,b,C) has absolute outer body phase a mod 9, inner phase b mod p relative to the real center, and finite collar C. For a local G/F step compute output with both actual cyclic tails, peel matching left/right periodic output, and shift seam by d. Next phases are a+d mod 9, b+d-delta mod p. The true endpoint gain delta is from the above center table. A cyclic seam with total drift D and actual half-width gain G would yield nondepleting outer and inner stocks iff 0<=D<=G, by selecting large enough initial stocks with the required residue and absorbing the finite transient excursions. Then the existing CompleteStep/RunCoverCertificate.macro_exists bridge would apply to a literal finite seed. This is a sufficient exact construction criterion, not an accepted witness.

For a given local output, choose its minimal collar; if two pure tails overlap choose the leftmost valid cut. All zero-collar choices represent the same bi-infinite output and differ by a bounded shift because the two primitive spatial periods (9 versus 4 or 5) differ. Canonicalizing such a choice therefore preserves existence of a bounded-collar recurrent trajectory, up to bounded shifts in the stock counters. The local output is exact on the finite comparison window since each non-9 period synchronizes the carry, and outside the window it is exactly the two corresponding periodic outputs. Canonical collar graph exhausted K<=3. At K=3:
- targets 0/1: 12,510,720 encoded states each, 2,451,840 valid edges each, no cycles.
- target 2: 7,819,200 encoded states, 1,567,998 valid edges, no cycles.
- target 3: 7,819,200 encoded states, 1,568,781 valid edges, no cycles.
No compatible moving seam in this restricted graph, including nonperiodic infinite paths with that bounded collar. Wider seams and other exteriors remain open.

## Other exploratory computations

Exact circular F/G ring census, requiring high and nonexception witnesses at every phase, both choices always allowed: p=3: 55 surviving labelled rings; p=4: 1; p=5: 1; p=6: 55, of which no primitive p6. Survivors are constant 18 and the 54 permutations of (a,9,18-a), a=0..8 (repeated for p6). This does not exclude additional bodies at p>=7 or calendar-dependent bodies. In particular the four above true centers use selected FFFG calendars, not robust all-calendar rings.

No autonomous bounded exterior cycles for p3/K2, p4/K2, p5/K1, p6/K0 in a safe-ring model with exact true head and canonical prefix length at most K. These are bounded exploratory computations, secondary to the positive center construction; not kernel-verified.

Next: different free exterior SCC with a genuinely moving two-stock interface, or variable-width/nonperiodic seam regeneration. Do not repeat the stationary predecessor search for these exact profiles, or treat the local center returns as decimal existence.
