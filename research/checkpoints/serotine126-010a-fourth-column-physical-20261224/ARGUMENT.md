# Physical fourth-column adapter

Status: complete proposed Lean source; no native execution or accepted theorem claim.

## Exact physical statement

The supplied word s is admissible at width L, with 3 ≤ L. One SAME iterPairs history supplies nine actual outer carries 010100100. Its first seven heads are (7,4), (14,8), (5,13), (11,7), (2,9), (5,9), (11,9). The initial third coefficient is in {9,17,18}. Every coefficient in the ninth actual row is at most 9.

The endpoint nine_step_fourth_column_support concludes:
- the initial fourth coefficient s 3 is in {2,4,6,8,9};
- the fourth coefficient of the SAME sixth row is in {4,5,6,7,9}.

No integer seed, orbit-membership assertion, arbitrary inverse row, earlier ancestor, or independent carry witness is introduced. No ordinary-control search or finite candidate census is repeated.

## Reused third alignment 和 derived width

The existing six_step_third_alignment is consumed directly after restricting the supplied nine-clock premise to its first six slots. It gives third coefficients 9,18,17,16,14,9,9 on exactly the same seven rows. Its original failed compile was diagnosed 和 minimally repaired in c4042e38f25b945cc4b9e263ea78a35154aa6ef1. The repaired import remains native pending; this consumer does not promote its status.

The initial width cannot equal 3. Admissible symmetry would identify s 0 with s 2, contradicting 7 ≠ 9. Thus 4 ≤ L follows from the original 3 ≤ L premise. The iterPairs width recurrence never decreases, so all four coefficients remain in range at every input row 和 the terminal row.

## Exact one-step bridge

For admissible q of width K ≥ 4, let b = carry q (K-4). Read the actual high carries outward through the accepted folded_carry_transition:
- h3 = (q3+b)/10 = carry q (K-3);
- h2 = (q2+h3)/10 = carry q (K-2);
- h1 = (q1+h2)/10 = carry q (K-1);
- h0 = (q0+h1)/10 = carry q K.

The low carries are l1=q0/10, l2=(q1+l1)/10, l3=(q2+l2)/10. These are the actual recursive carries with inlet zero. The scalar step's h0=g guard therefore succeeds for the actual total carry g.

For g=0, folded_emission_no_overflow gives all four scalar output formulas. For g=1, folded_emission_overflow 和 folded_delay_update give the delayed high digit in each interior formula. The outer coefficient equals 1+q0%10. The accepted carry_bounded theorem restricts the actual total carry to zero or one. Consequently scalar step(quad q,g,b) equals some(quad(nextColumns q K)) exactly.

## Nine actual bits, one scalar run

At time k use b(k)=carry(actual row k)(actual width k-4). Admissibility 和 carry_bounded give b(k)≤1. The code is b0+2b1+4b2+8b3+16b4+32b5+64b6+128b7+256b8. The private encode9_spec proves code<512 和 every literal decoding equation using omega. It does not choose any new carry.

Nine uses of physical_step identify every scalar row with the supplied iterPairs row. Six withPrefix checks use the original head premise 和 reused third alignment. The scalar terminal check follows from the original whole-row bound at positions zero through three.

The resulting candidate equality returns exactly the fourth coefficient of row six. Applying candidate_support to the bounded initial fourth coefficient 和 the actual nine-bit code gives the two support sets. That dependency's separate finite kernel proof is not duplicated here.

## Complete type 和 verification boundary

The imported audit repeats every premise 和 both exact disjunctions; it does not hide a width or a substituted row behind a predicate. Source 和 audit include the fully qualified axiom query. All proof bodies are present, without sorry, admit, custom axiom, native_decide, or source placeholder.

The only new dependency work is the exact physical adapter. The scalar source is frozen at 3cdfe40fc717265de2a5f8dd31cfd34614142a10 (unchanged in b8e044caa54f242b813b18789ced56df3ca8643e). The alignment's public contract is byte-identical after c404's eight local type annotations. Both imports require genuine native acceptance before this module can be accepted.

Textual/source checks do not replace strict compilation, official same-object replay, the full imported-type audit, or actual axiom output. None of those commands ran for this consumer. No active Lean source, registry, workflow, or Git ref was changed.
