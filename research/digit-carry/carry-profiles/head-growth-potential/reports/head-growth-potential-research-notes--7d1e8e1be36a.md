# Growth-density correction

The assertion n + rev(n) ≤ 2n is false: rev(n) may exceed n. Every conclusion based on an asymptotic log_10(2) growth-density limit is retracted.

A correct exact bound uses the original folded head q0 in {1,...,18}. Define potential p(q0) by the ordered values

[0,0,0,1,0,1,1,1,2,1,1,1,2,1,2,2,2,3].

For actual G, q0' = q0−9 if q0≥10, and q0'=10 if q0=9 with incoming high1. For actual F, q0' in {2q0,2q0+1} if q0≤8, or 18 if q0=9 with incoming high0. Direct checking of these finite edges gives

2*g−1 ≤ p(q0)−p(q0')

for every physical transition (g=1 for G). Summing gives 2G−T ≤ p(start)−p(end) ≤ 3. In a closed head macro, G/T ≤ 1/2. This is an elementary finite arithmetic proof, not a Lean kernel claim.

## Impact and corrected scope

- Exact P5 charge constraint T≡0 mod6, added periods divisible9 survives. Width gain90 in a closed head macro needs T≥180, not299; a 128-clock P5 scout remains incapable of a fixed-cap return.
- Exact scalar stock charge constraints survive. Growth18 in same-parity closed macro needs T≥36, not60. The performed 128-clock exact trace and its negative scoped receipt are unaffected.
- Blob 98dfb6ab7492803f21317e7f940fc4d89a39c054: variable-calendar single stride3 affine lane analysis yields a necessary restriction that late G→F boundaries occur at growth count1 mod3. Its claimed contradiction from density3/7 is retracted; 3/7≤1/2. Independent strict-GF affine no-go arguments 75f2d5... and b242de... do not invoke the false density bound and remain as stated.
- Local seam/pulse algebra packets ba58f8355eb6539ea78bd5114e3050f1071cee51 and 8d4c2229553bb5b0d662b00a5337e527d6e8032f: local exact transformations unaffected. GGFG density3/4 remains incompatible with closed actual head by the corrected bound. GFGFGFF density3/7 is NOT ruled out; it has an explicit head0 cycle. Six consecutive flat clocks remain impossible by head doubling, independently.
- Weighted directed p6 role graph source 6a9f4d1ec16be187f79892d4320c7b81a6410bbb uses the invalid logarithmic density threshold. Any absence of exact SCC role targets is independent of weights, but weighted density exclusions are void; head0 product itself enforces the correct 1/2 bound. No positive or negative claim may rely on those weight thresholds.
- Exact head2 obstruction for the particular GFFF GFF repeated calendar, exact local arithmetic, carry/terminal replays, scoped finite graph results, and digit-sum charge congruences remain independent of the error.

No Lychrel existence theorem has been proved.

## Corrected additional stride3 argument

An independent repair of the scoped stride3 affine no-go is recorded in blob bb0b68f465f9e1d12cfafa7ac0aa6b5ba21aeb88: fixed residue masks make categories invariant under finite payload changes; if a reduced coordinate spans all F3, a first F output spans range12, incompatible with the fixed single category of a second successive F. After ≥3 G clocks the independent stride3 bit lane has ≥2 independent contributors per occupied lane and therefore spans F3. Thus Fs are eventually isolated; the valid earlier G→F mod3 restriction then forces ≥3 G between late Fs, contrary to the exact head potential. This recovers the scoped no-go without the erroneous logarithmic bound.
