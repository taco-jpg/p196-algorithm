# Original16 low-tail refinement

Status: complete source; independent review pending. Native elaboration, kernel replay and endpoint audit have not run.

## Original-row premises

Use the same cap witness and block b in {0,80,160}, with width at least8. The actual original rows satisfy:

- Q16.take5=[17,p,q,r,s], where p is2or11, q is5or14, r is1or10 and s is3or12.
- Q17.take4=[10,7,6,4] and actual H17(4)=0.
- Q18.take7=[1,15,12,8,A,B,C], where A,B,C are each3or12.

No selected A1 history or additional carry choice is a premise. The theorem is a local original-row necessity, not a whole-branch exclusion.

## Three actual moving edges

Original16 is moving with clock1. Its source depths6,7,8 map to actual original17 depths5,6,7. The source's actual high carries at those depths remain separate. The low carry after its first four coordinates is bounded by1 using all p/q/r alternatives. Since s has remainder2or3, adding that low carry does not cross9; the next low carry is exactly s/10.

The depth6 output for the actual original17 fifth entry U is
(z+s/10)%10 + (s+(z+c)/10)%10 = U,
with z<=18 and actual c<=1. The copied three_twelve_output_lower gives U>=2.

## Original17 stationary inverse

Original17 has clock0. Its given four-prefix supplies low carry0 at the fifth coordinate. The actual recurrence H17(4)=(U+H17(5))/10=0 and target A in{3,12} give exactly:

- U=1,H17(5)=1,A=3; or
- U=6,H17(5)=0,A=12.

The lower bound U>=2 removes the first alternative. Thus U=6, A=12 and H17(5)=0. Substituting output6 into the actual moving16 depth6 equation gives the actual original16 sixth entry in{3,12}.

Apply the same argument at depths7 and8. The newly fixed original17 entry6 keeps its next low carry0. Its previous high carry0 supplies the next actual zero-quotient equation. At each stage the moving16 lower bound removes the stationary inverse's entry1 alternative.

The second stage fixes original17 sixth=6,H17(6)=0,B=12 and original16 seventh in{3,12}. The third stage fixes original17 seventh=6,H17(7)=0,C=12.

## Exact conclusion and provenance

The source returns A=B=C=12; Q17.take7=[10,7,6,4,6,6,6]; actual H17(5)=H17(6)=H17(7)=0; and actual Q16 sixth/seventh in{3,12}. It does not choose either original16 carry, derive an extra width, or exclude the full A1 case.

Twelve complete private declarations are copied exactly from ad1283c4f03dad2d7329dff05f4ab7359a049472, whose complete source review is e0c7468c23108c52de5fcfa3c09da9150ec79115. Only the original-row adapter is new. All six direct imports are existing accepted foundations. The exact helper map records every complete copied body hash.

No compiler, source parser, solver, census, archive, cache, ledger or ref action was performed for this packet.
