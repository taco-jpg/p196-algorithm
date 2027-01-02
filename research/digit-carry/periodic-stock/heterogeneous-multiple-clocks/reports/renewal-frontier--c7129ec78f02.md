# Complementary reserve species: neutral exchange and moving-seam rank obstruction

## Exact third species

Let C=A[:8]++[9,7,9,5,9], D=B[:8]++same, J=A[:8]++[9,4,6,9,5,9], J'=B[:8]++same. With E=A^3, source aliases X/X'=A^3/B^3, Y/Y'=C++E/D++E, Z/Z'=J++E/J'++E. The same P=[13,5,9,5,9]++E, terminal E, c0=0 and full 18-clock seam vector apply to all six tiles. Any finite tile list containing at least one Y/Y'/Z/Z' is safe at all ages 0..18. At age3 the respective alias rows differ; at age4 X=4^27, Y=4^9 [8,7,7,8] 4^27, Z=4^9 [12,0,6,9,6] 4^27. Thus age5 physical aliases coincide within each species. Local Python exact per-clock prefix/six loops/terminal replay PASS, 1564 independent literal cases. JS reproduction certificate-complementary.js was published at 51e0c4db17faf0fd339080a83ac70c80fee97273; Lean 4.19 draft at 93f7a95fcba1fec650544161abed3f65c41fdd62 (uncompiled, no accepted theorem claim).

Species widths (27,40,41), relative charges (0,5,4) mod9. Thus 3X and YZ both have width81 and charge0. This is neutral arithmetic compatibility, NOT a physical reverse-add substitution.

## Exact moving-seam charge transport

For a region I=[a,b) of folded columns and a homogeneous reference phase beta in {4,8,16,14,10,2}, set D_I=sum_{i in I}(q_i-beta). In each true F/G step beta' = 2*((beta+floor(beta/10)) mod10), so beta'=2beta mod9. With V=l-h (+d in G), the exact column identity in README implies

D'_I = 2D_I + V_a - V_b (mod 9).

If the target interval changes to I', then

D'_{I'} = 2D_I + V_a - V_b
          + sum_{i in I'\I}(q'_i-beta')
          - sum_{i in I\I'}(q'_i-beta') (mod 9).

For adjacent regions the internal seam potentials cancel. This is an exact variable-cut law; additions at the true center must be included as new columns, not ignored. The Y/Z charges can cancel at the whole-region level while remaining nonzero individually until there is actual seam flux or exchange of columns. The two-region law remains valid under arbitrary mixed F/G clocks, no fixed period premise.

## Why neutral exchange does not yet yield pair birth

If all q_i=beta in a nonempty finite region and the full seam closes, beta != 9 ensures all outgoing low carries and outgoing high carries are forced to c=floor(beta/10) independently of the incoming carry. Closed low/high endpoints therefore force every carry in the segment to equal c. In G, the stored high output digit at the ending seam is (beta+c) mod10, so closed seam also forces the same digit at the start. Hence every output column equals 2*((beta+c) mod10)=beta'. The homogeneous region is exactly homogeneous again.

Iterating under arbitrary mixed clocks proves that a 3X region cannot generate YZ while its full ports close at EVERY clock, even though width and charge agree. A direct closed-interior birth is therefore impossible in this architecture; the necessary new mechanism is actual seam flux, variable cuts, or ingress from a nonuniform boundary. This is a universal conditional obstruction, not a finite cap scan.

## Rank budget for stock-only phase return

For a hypothetical phase-return macro of p divisible by 6, fixed exterior/center cap widths, zero total seam flux, and return to the same stock alphabet, the count changes satisfy

5*(DeltaY-DeltaZ) = 0 mod9, hence DeltaY-DeltaZ = 0 mod9.

The increase of folded stock width is
DeltaL=27 DeltaX + 40 DeltaY + 41 DeltaZ
      =27 DeltaX+81 DeltaZ+40(DeltaY-DeltaZ),
therefore DeltaL = 0 mod9. Any positive stock-only growth is at least 9 folded columns. If exact complementary birth changes Y and Z equally, DeltaL is divisible by 27. This restriction is not imposed on architectures whose cap widths or seam flux change.

The homogeneous six-phase reference returns after multiples of 6 clocks. Any genuine growth increases decimal width by exactly 1, and no four consecutive growths are possible: at a G step the new outer folded sum is 1+(q0 mod10), so a run of G can continue at most through 9,10,1. For an even-to-even phase return with fixed cap widths, gaining at least 9 folded columns requires at least 18 G clocks; since runs of G have length at most3, at least 5 separating F clocks are necessary. Hence p>=24 if p is a multiple of6. Exact paired-count positive growth needs at least54 G, at least17 separating F, hence p>=72. These are necessary only in the stated stock-only, no-flux architecture.

No recursive physical renewal, finite seed with all-time safety, or verified Lean theorem has been established. The distinct next target is a nonuniform boundary-driven neutral exchange with true variable cut movement, not a closed homogeneous substitution or a fixed finite-horizon padding search.
