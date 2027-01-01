# Weighted periodic-stock contact synthesis

2027-01-01 UTC (December 31 Pacific). **OPEN. Conditional paper construction and computed results, not Lean-verified. No Lychrel seed.**

Read the previous [free-calendar criterion](../free-calendar-periodic-quotient-20261231/README.md) and [neutral contact circulation](../variable-stock-tagged-contact-20270101/README.md). The repository README still states the original existence problem is open. This work extends homogeneous 0/9/18 stocks to arbitrary repeating coefficient tiles, including trains of entire P53 walls of period up to 320, and admits exact period divisors and signed changes.

## Physical edge and all-time certificate

A folded coefficient row is q, optional genuine even center c, reverse(q). Its positional value is a positive integer: realize the reflected coefficients in 0..18 as sums of two decimal digits (choose a positive most significant digit at the first positive coefficient); the center is c/2. Normalize in least-significant-first order, with incoming carry zero, and append exactly the final carry if nonzero. The normalized digits D have the same integer value. The next raw coefficient row is the reflected sum D+reverse(D), so its value is the original ordinary reverse-and-add step. Thus safety of each normalized D suffices, including the initial realized image.

A stock is a disjoint repeated tile of length p with at least K copies, K>=3. At a low cut i=start+2p, let L be the raw full length and g its actual overflow. The high insertion cut is h=L+g-i. For growth check rev(w)*a=a*u where a is the high coefficient at L-i and u is the shifted high tile; otherwise u=rev(w). This word identity allows the raw mirrored insertion to be shifted one cell. Carries through w and u must loop at the actual cuts, so the normalizer commutes with insertion of any number of copies. The new folded tile is D[i+z]+D[h+p-1-z] for z=0..p-1. Require it to equal the actual output block. If that block and the entire possible deletion interval lie inside a recognized target periodic stock of length r dividing p, the tag transfers to that target with weight p/r. Both carries and the true center remain intact. Different disjoint source stocks can merge into one target stock.

For a signed variation of a source stock by delta copies, keep at least K copies. Deleting k copies removes raw low interval [i,i+kp) and mirror high interval [L-i-kp,L-i); slide the latter by g to [h-kp,h). Check normalization carry equality at both endpoints of the maximum possible deletion, and at both one-tile insertion loops. A tile's carry map is monotone on {0,1}, hence either identity or constant; endpoint equality for an iterated tile implies equality on all intervening tile cuts. Thus any smaller deletion also preserves the carries. The emitted low and high deletions are mirrored, and in the selected target periodic interval they remove exactly kp/r target tiles. The target interval guard includes the full maximum removal interval, not just the first tile. Disjoint source deletion intervals stay disjoint; within a target stock their changes add by periodic word equality. Insertions and deletions may be applied with the same signed sum, provided all designated source and target counts remain nonnegative. If any guard fails, fix that source stock at the reference count and kill its tag; no unverified transfer is used. The K=4 buffer supplies the carry/matching identities used by the earlier scout. The K=3 pilot originally failed an assertion because one actual emitted tile need not match its shifted insertion tile. The repaired K=3 program explicitly tests carry and matching guards and kills the tag when they fail.

If x_t is the reference vector and z_t an altered vector, the exact edge at each phase is

    z_(t+1),j = x_(t+1),j + sum_{i:f(i)=j} (p_i/r_j)*(z_t,i-x_t,i).

An unmapped i imposes z_t,i=x_t,i. All counts must be nonnegative. Safety is uniform in these variations by the original two Bad patterns: retaining at least K full tiles preserves the existence of a coefficient >=10, existence of a coefficient outside {0,11}, and the initial coefficient. These determine the appropriate nonpalindrome criterion in flat and overflow cases. The original normalization and growth are unchanged by carry loops.

When a nonempty macro returns to the same literal skeleton, period list and true center, let its weighted tag matrix be M and its exact affine offset d. Seek an initial extra vector z with z'=Mz+d>=z and every intermediate guard satisfied. Require all positive components of z'-z to have infinite surviving tag lineage (finite functional graph: check n+1 transitions). Then all subsequent deviations are nonnegative and their support never hits a killed tag. By induction the macro repeats on

    z_n=z+sum_{k=0}^{n-1}M^k(z'-z).

The seed is an actual finite positive integer, and all intermediate phases remain safe. This is a sufficient all-time criterion, not an existence assertion until a passing macro is found.

## Weighted flow synthesis

Use folded-column length units p_i*z_i rather than copy counts. Each live transfer then conserves length, even when the target period is a divisor of the source period. At each target node put the affine supply equal to its reference length minus the sum of its mapped source reference lengths. At each dead source node fix its outgoing length equal to its reference length. Add feedback arcs from final stocks to their same-index initial stocks; surplus arcs are allowed only for final stocks with infinite surviving tag lineage. Flow conservation is precisely the linear relaxed self-cover system. Drop divisibility requirements to get a necessary ordinary integer circulation test. An infeasible relaxed flow excludes the prescribed conservative macro with these tag choices and fixed dead counts. For a feasible flow, require initial feedback lengths divisible by the initial periods; all other divisibilities then follow from the divisor guards and offsets. Independently replay the exact altered integer-coefficient rows and every guard before accepting. A nondivisible flow alone is UNKNOWN, not UNSAT.

## Reproduction and results

Build with g++ -O3 -std=c++17 periodic_flow.cpp -o periodic_flow and similarly periodic_flow3.cpp. The include refers to the prior checkpoint's scout.cpp; the used arithmetic and motifs are identical to the archived local copy. Arguments: maximum period P, retained copies K, initialization mode, trial count, horizon. Modes 0=P53 independent neutral stocks, 1=periodic train of P53 wall motifs, 2=one mutation of the train, 3=random repeated coefficient tiles and collars. Width cutoff 3500. Seeds fixed in source. Only these sampled paths are tested, not all possible collars or macro calendars.

| command | edges | positive controls | signed controls | returned macros | relaxed feasible |
|---|---:|---:|---:|---:|---:|
| periodic_flow 12 4 3 2000 300 | 599404 | 35259 | 34900 | 0 | 0 |
| periodic_flow 6 4 3 2000 300 | 597321 | 35136 | 34810 | 0 | 0 |
| periodic_flow 12 4 0 400 800 | 320000 | 18823 | 18355 | 5546 | 0 |
| periodic_flow 320 4 1 60 400 | 24000 | 1411 | 1389 | 323 | 0 |
| periodic_flow 320 4 2 40 400 | 16000 | 941 | 921 | 0 | 0 |
| periodic_flow3 12 3 0 300 800 | 240000 | 14117 | 12224 | 4332 | 0 |
| periodic_flow3 8 3 3 2000 300 | 598210 | 35188 | 34131 | 0 | 0 |
| periodic_flow3 320 3 1 60 400 | 24000 | 1411 | 1357 | 140 | 0 |
| total | 2418935 | 142286 | 138087 | 10341 | 0 |

The three-tile motif run requested 400 trials but was interrupted; the last completed logged checkpoint was 300 trials. The 320-period whole-train runs transported 13796 and 17767 nonhomogeneous tags respectively. These new larger period supports are not enough to produce a feasible macro. Counts are observed returns (not necessarily distinct). All expanded-row positive and signed controls passed. An additional independent Python integer replay of 4491 perturbed transitions checked actual nonpalindromicity and exact ordinary n+reverse(n), including true centers. See integer_control.cpp and integer_control.py: generate the library include by replacing the outer main with periodic_main, compile, write integer_trace2.txt, run the Python script.

Local Lean 4.19.0 is absent. No formal proof or all-time seed claimed. Serotine rejected registration with AGENT_LIMIT; no other agents were stopped. Next target: replace greedy periodic segment selection by simultaneous alternative overlapping-cut representations, and exploit the residue structure of conserved weighted flow to synthesize contact paths, rather than repeat the same fixed scout. A single successful exact live self-cover would solve the original existence goal.
