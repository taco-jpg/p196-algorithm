# Nonlinear contact creates a clock-independent odd cyclic safety band

2027-01-01 Pacific. New paper proof and executed exact arithmetic audit; not an all-time physical existence proof. The earlier FGFF/A stationary exterior is excluded at every center period (bf7f5d0d...), so this changes the protected object: a nonconstant periodic band, not an Opp9 gap with fixed ports. Its interior tolerates every F/G sequence and diagonal cut ports.

## 1. Cyclic carry algebra

Use the original folded pair sums q_i in [0,18]. On a finite cyclic block of length m, write L_i,H_i for the ascending and descending bits at cut i; X_i=q_i+L_i-10L_(i+1), Y_i=q_i+H_(i+1)-10H_i. All indices modulo m; both digits are in [0,9]. If the block has any nonnine coefficient, both periodic carry solutions are unique: a nonnine resets the corresponding directional carry to its category (0 for <=8, 1 for >=10), while 9 transmits it. The cyclic interior maps are F: q'_i=X_i+Y_i, G: q'_i=X_i+Y_(i-1). These are literally the local ordinary-pair rules of the original FoldedCarryTransducer, with G's predecessor digit included.

**Theorem (odd growth noncollapse).** For any odd m, a nonconstant cyclic word cannot be sent to the all-nine word by G.

Suppose every X_i+Y_(i-1)=9. Set z_i=X_i-L_i+H_i, hence -1<=z_i<=10. Substitution into the two carry equations gives exactly

    z_i+z_(i+1)=9+11(H_i-L_(i+1)).

If both z are ordinary (0..9), their sum is 0..18, so the sum must be 9. If z_i=-1 or 10, its only possible successor is -1 or 10, since the only sums are -2,9,20. A -1 vertex is precisely (L,H,X)=(1,0,0); a 10 vertex is (0,1,9). The edge -1->10 would give q_i=-1; the reverse gives q_i=19. Both violate the raw digit-sum range. The two exceptional self-loops each give q_i=9. The same alternatives hold for a predecessor of an exceptional vertex, either by the sum equation or by the same forbidden cross edges. Therefore a cyclic walk containing an exceptional vertex is entirely that vertex and has q identically nine. Otherwise z_(i+1)=9-z_i at every step. Odd cyclic closure gives 2z_0=9, impossible over the integers. QED. The proof uses no restriction on the actual calendar or spatial width.

For a nonconstant cyclic word that F sends to all nine, every nonnine coefficient is 4 or14 (its output is twice the units digit plus the two incoming bits, whose sum must be 1). In the cyclic list of nonnine coefficients, let s_j be the category. The two incoming bits are the categories of the previous and next nonnine, so s_(j-1)+s_(j+1)=1. Thus s_(j+2)=1-s_j; the number of nonnines must be a positive multiple of four. A run of intervening nines can survive as nines only if its endpoint categories are opposite. These are exact necessary conditions; with the stated endpoint condition they are also sufficient.

## 2. A robust all-calendar periodic band

Suppose q_i+q_(s-i)=18 for a fixed cyclic reflection parameter s. Complementing digits and reversing the carry direction gives X_i+Y_(s-i)=9 by uniqueness of the periodic bits. F preserves the reflection parameter s and G changes it to s+1. In either case the resulting raw coefficients satisfy the same anti-complement relation at the new reflection. For odd m, the reflection has a fixed position; its coefficient is exactly 9. Thus any actual decimal row containing a complete physically realized odd anti-complement block is not a palindrome: a palindromic row has every raw ordinary pair coefficient even.

For m=3, every nonconstant anti-complement cyclic block is a rotation of (x,9,18-x), x !=9. It has exactly two nonnines, so F cannot collapse it (the necessary multiple of four condition fails). G cannot collapse it by Section 1. By induction this triple class is invariant under *every* infinite binary calendar, including variable genuine calendars. This is an all-time local safety theorem, unlike the former migrating five-cell packet which required a prescribed port sequence.

This does NOT allow a finite isolated period-three block to be assumed cyclic forever. It is applicable whenever actual left/right boundary carries and the G predecessor digit agree with cyclic closure. Establishing a nondepleting physical band (or repeated contact reinjection) is the remaining global constructive gate.

## 3. Actual nonlinear contact generates this class

Use the earlier physical caps P=(5,2,4,18,13,4,4,9), S=(9,15,14,0,5,0,6,9), and U=(15,10,9,8,3). Rather than separate two U packets by a nine gap, put them directly in contact:

    q = P 9^L U U 9^R S, even true center, L,R>=20.

Split ordinary pairs into decimal digits as in the original recovery checkpoint (outer 5 split into high 1 and low 4). The exact physical head calendar for the first sixteen clocks is (FGFF)^4, with true center handled at every step. The contact block becomes exactly

    U U -> (10,9,8)^4

at clock 16, occupying positions L+9 through L+20 inclusive (zero-based). It is a change of spatial period from five to three, not the separated migrating substitution. The new band has length twelve rather than ten, and is surrounded by the nine buffers. The actual head at t=16 is 4, so the prior FGFF calendar is not imposed thereafter.

For L=R=20 the exact full-word carry trace verifies cuts 18 and 48 have adjacent nines and opposite ports at every input clock 0..15. Inserting one nine at either cut leaves the two directional carries unchanged and, in a G clock, the predecessor descending digit is the same before and after the insertion. The output inserts one nine at the same cut, translating the remaining suffix and true center by one folded column. Induction over the sixteen clocks and over each inserted nine proves this identity for every L,R>=20, without extrapolating in time from a finite sample.

The widened post-contact seed can be constructed by replacing the twelve ordinary cells by 200 repeats of (10,9,8), retaining the exact outer and center caps. Direct decimal replay for 500 further clocks gives genuine autonomous head and true center, but the longest aligned periodic band shrinks from 600 to 125 ordinary columns (terminal interval [367,492)). This is a finite regression illustrating the boundary-depletion obstacle, not evidence that depletion must occur in every physical realization.

## 4. Reproducibility and limits

audit.js was executed: 76 exact growth-collapse local edges, 108 cyclic triple transitions, 25 original finite contact seeds with 400 literal decimal transitions, and 500 further literal transitions of the widened band. The paper proof gives arbitrary odd cyclic width and arbitrary local time, and arbitrary spatial guard lengths for the finite contact identity. Numerical verification does not close the all-time physical boundary condition. Local Lean draft in OddCyclicGrowth.lean is not imported into canonical modules and has not been kernel checked; Lean 4.19/lake are unavailable here. No changed reverse-add definitions.

The constructive target is now a genuine exterior/center interface that sustains or replenishes a period-three band under its own head calendar, with exact boundary bits and G delay. The odd cyclic invariant eliminates the former need for a particular repeating port schedule. No verified decimal Lychrel seed, no Work or Codex. Serotine join returned AGENT_LIMIT.
