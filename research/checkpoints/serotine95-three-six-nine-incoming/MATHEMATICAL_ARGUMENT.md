# Actual [3,6,9]: complete incoming cover

Status: authored Lean source; genuine review 和 native acceptance pending. P196 remains UNDECIDED.

## Statement

For k>0, supplied canonical actual row d of orbit196 at timek, W≥4, 和 folded columns[3,6,9], the source gives W≥6 和 one SAME canonical predecessor r at k−1, widthL≥5, complete admissibility, exact nextWidth, 和 every emitted-column equality. This predecessor grows, L+1=W. Its retained alternatives are [12,3+9*u,6+9*v], u,v,t≤1, with actual low carries[0,1,u,v] 和 reflected carries[1,u,v,t]. BoundaryL5 givesv0 和 t=u; boundaryL6 givest=v. No actual occurrence or global exclusion is asserted.

## Nongrowth is incompatible with the actual orbit

The accepted generic head cell takes output3 to predecessor outer1, low carry0, reflected carry1. The accepted small upper cell takes output6 to predecessor second13. The accepted Global theorem applies directly to this SAME canonical predecessor at k−1, with exactly five arguments, 和 gives second≤10. It requires neither positive predecessor time nor a new width assumption. Thus nongrowth is excluded without strengthening callers.

## Growing predecessor

The accepted head equations give outer12 和 low carry1, while leaving the reflected carryu binary. The second-column scalar equation, with its exact reflected quotient, gives second3+9*u; accepted affine_low_carry gives low carry2=u. The third-column scalar equation gives third6+9*v; the same accepted carry helper gives low carry3=v. The reflected quotient retains the next bitt. Both new scalar lemmas split all relevant bounded bits symbolically in Lean, normalize numerals 和 apply omega. No scalar census was executed.

## Width boundaries

At currentW4, reflection equates current columns6 和9, a contradiction. The accepted actual predecessor helper therefore receivesW≥5. At predecessorL4, reflection would give3+9*u=6+9*v, impossible. HenceL≥5 和W≥6.

AtL5, the central folded column6+9*v equals twice the actual central digit, forcingv0. The actual cut identityL−3=2 givest=u. AtL6, L−3=3 givest=v. No u0 condition is imposed atL5. The first informal draft incorrectly fixed the high cut; CORRECTIONS.json records its withdrawal before source publication.

## Reuse 和 verification

Twelve complete private declarations are literal accepted reuse: ten generic declarations from SixteenNineNineFive, one small nongrowing declaration from TwoElevenThirteen, 和 affine_low_carry from OneSevenSix. Their exact whole-source hashes 和 original three-stage acceptance records are retained. Global source3700B, accepted object133256B, its original three-PASS record 和 saved518-check intake are bound without reading object bytes or executing old proofs.

The source/audit pair has exactly one public endpoint, nine explicit callers, raw type998B 和 trimmed type992B. Both types match literally. The author checker85/0 verifies source/API bindings; it does not compile Lean. New source must compile, pass official same-object replay, 和 pass complete imported-type/axiom audit before acceptance.
