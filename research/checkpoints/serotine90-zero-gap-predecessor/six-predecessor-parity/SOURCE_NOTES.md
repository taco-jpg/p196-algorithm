# Six-predecessor parity: SAME finite nongrowth source

Status: complete excluded Lean source, native verification pending.
Module: P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity.
Sole import: P196.Foundations.LychrelDigitSums.

Source: 9afc88b0d3d0cfcb1ecdd254e5018a51147716e0 (6,989 B).
Preserved substantive partial: 64a84af92afdd96ddb4f8f88251e5b4b498070f6 (3,053 B).
Full public types: c9dd21852ba2c9055cf86ec355977af321bfb755 (2,856 B).

Ordered audits:
1. six_window_nongrowth_predecessor_carry_parity
2. physical_six_predecessor_port_parity

## Exact necessary conclusion

Let a be one admissible source of width L=2*j+13, with actual terminal carry0. The supplied successor window occupies positions j through j+6. Its centre is j+6.

The general endpoint takes B,E≤1 and these actual output assumptions:

- output at j is14;
- output at j+2 is4+9B;
- output at j+4 is8+9E;
- output at j+6 is6;
- outputs at j+1,j+3,j+5 differ from9.

It returns the public predicate SixPredecessorParity a j B E:

    carry a(j+6)=1;
    a(j+6)=2 or12;
    (carry a j+B+E)%2=1;
    carry a j=0 implies B+E=1;
    carry a j=1 implies B=E.

No lower bound on j is needed. Every carry is an actual carry of a.

The physical endpoint accepts a supplied full finite successor p with
forall i<L, nextColumns a L i=p i. It takes all seven literal coefficients:

    p j     =14
    p(j+1) =3+9*carry p(j+2)
    p(j+2) =4+9*carry p(j+3)
    p(j+3) =1+9*carry p(j+4)
    p(j+4) =8+9*carry p(j+5)
    p(j+5) =5+9*carry p(j+6)
    p(j+6) =6.

The conclusion is Admissible L p together with the SAME predicate, instantiated with B=carry p(j+3), E=carry p(j+5). Thus the selector bits belong to the SAME supplied p; no independent carry assignment replaces them.

## Local non-nine quotient reset

For x≤18 and l,z≤1, let the actual nongrowth emission be

    Y=(x+l)%10+(x+z)%10.

If the two quotient values (x+l)/10 and (x+z)/10 differ, the only threshold crossing is at x=9 with unequal binary inlets. The emitted sum is then9. Consequently Y≠9 forces equal quotients.

The new source proves just this three-Nat scalar implication by omega. It does not regenerate a non-nine inverse grammar or table.

For the same emission, reduction modulo2 cancels the even contributions 2x and10 times the quotients:

    (l+z)%2=Y%2.

This arithmetic fact is stated in a separate narrow four-Nat helper.

## Actual two-position parity link

Fix an actual source index i with i+1<L and nextColumns a L(i+1)≠9. At column i+1 the public Foundation formulas give

    carry a(i+2)=(a(i+1)+carry a(i+1))/10,
    carry a(L-(i+1))=
      (a(i+1)+carry a(L-1-(i+1)))/10.

The non-nine reset identifies these two actual quotients. The exact index equality
L-(i+1)=L-1-i then gives

    carry a(i+2)=carry a(L-1-i).

The right side is precisely the reflected inlet used by the current output at i. Substitution into the current emission parity yields

    (carry a i+carry a(i+2))%2
      =nextColumns a L i%2.

The reset is applied at the NEXT column. No identification of the current source's own two outgoing cuts is assumed without its required next-output guard. This offset is the main physical linkage in the proof.

## Centre output6

The width identity is rewritten as L=2*(j+6)+1. Source admissibility gives the actual central coefficient x=a(j+6) even and at most18. Its incoming carry c=carry a(j+6) is binary.

The existing odd_center_no_overflow theorem gives

    2*((x+c)%10)=6.

For c=0 the possible coefficients would be3 or13, contradicting centre evenness. Therefore c=1, and the remaining possibilities are x=2 or12. The source proves this in a two-Nat helper. No assumption about a numeric palindrome is used.

## Combining the three actual links

Write l=carry a j, m=carry a(j+2), n=carry a(j+4). All three are bounded actual bits. Applying the link at j,j+2,j+4 gives

    (l+m)%2=0,
    (m+n)%2=(4+9B)%2,
    (n+1)%2=(8+9E)%2.

The first equation gives m=l. The next two imply

    (l+B+E)%2=1.

With B,E bits, l=0 forces B+E=1; l=1 forces B=E. The concluding arithmetic is isolated in a five-Nat helper. It has no large physical-row proof context.

## Complete successor transport

The physical adapter calls the accepted
NormalizationBridge.admissible_next a L ha.
Its width is reduced using the supplied actual carry a L=0. It then calls
NormalizationBridge.admissible_congr L (nextColumns a L) p
with the COMPLETE finite successor equality.

Only after obtaining Admissible L p does it use carry_bounded p L to bound B and E. The intermediate output guards follow directly from 3+9A,1+9D,5+9F: these offsets cannot equal9. Their actual source carries remain exactly those named in the public hypotheses.

All seven coefficient assumptions are preserved. The proof does not choose another row, truncate the finite equality, change the width, or introduce a free inlet.

## Reused source/API evidence

The directly inspected original Foundation blob is
8a865176625283648a8a20dd2411ed77670eb0a2.
Its bytes match the previously retained original Foundation source.

Public APIs reused:
- DecimalDigits.carry_bounded;
- FoldedDecimal.folded_carry_transition;
- FoldedDecimal.folded_emission_no_overflow;
- FoldedDecimal.odd_center_no_overflow;
- FoldedDecimal.Admissible and nextWidth;
- NormalizationBridge.admissible_next;
- NormalizationBridge.admissible_congr.

The earlier f47ef8ea7a231805fe9d543fd7bb21c06b80b230 source and existing NeutralRunInverse grammar are context only; neither is imported. Their Route phase can later supply the low carry at j, while this result constrains that SAME low carry relative to p's two actual selector bits. No Route theorem or inverse-cell uniqueness theorem is re-proved.

## Scope and verification limits

This is a necessary correlation. It does not claim that every target selector mask is realized, eliminate all masks, manufacture a predecessor, or assert membership in orbit196. Root's separate finite diagnostic is not used as a proof certificate.

The scalar/actual-link partial is byte-preserved in the complete source. The source contains no sorry, custom axiom, native_decide or finite decide table. Ordinary decide is used only for fixed numerical inequalities on1,3,5. There are exactly two public theorem audits.

All saved source/API/notes artifacts receive exact remote readbacks. Independent source/API review by zero_gap_review passed: ac44dda8db325a51356d78055b98180dbb49da53 (3,418 B; 14 checks). The complete review was fetched and read, with no correction requested. This is source/API review only; canonical native acceptance remains pending. No compiler, kernel replay, controller execution, artifact payload download or ref mutation has occurred. Root retains the native gate and publication decisions.
