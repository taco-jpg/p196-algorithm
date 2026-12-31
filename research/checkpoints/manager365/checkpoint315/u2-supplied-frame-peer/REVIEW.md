# Independent supplied SevenStepFrame review

## Decision

PASS_SOURCE_API_ONLY_UNCOMPILED for source464bf8db5c4b743d6dd688579e7038ba30fd6019, public audit9a379c9e251f85dea1850fabab4fd6756bd669cc 和 combined audit93e3be6726b9271896fdd450c3f9a7fad4927939. No concrete candidate source/API defect was found. This is an independent source-level result; it is not a native or kernel claim.

The exact public theorem accepts26 literal frame parameters, the complete supplied frame 和 the same d/L six-prefix. It returns the entire same frame first 和 the same six-prefix second. Its additional conclusions are14<=L, the three six-prefixes below, n0=1 和13 true carry equalities. All seven original canonical rows, widths, parameters 和 later row constraints remain.

## Mathematical assessment

Write X=columnSum e1 J1, Y=columnSum e2 J2, Z=columnSum e3 J3, cQ(i)=carry Q i, betaQ(i)=carry Q(K-i) at the row's own widthK.

| SAME row | Six-prefix | Ordinary cuts | Reflected cuts |
|---|---|---|---|
| X/e1/J1 | [1,7,5,18,14,5] | cX5=1,cX6=0 | betaX5=0,betaX6=0 |
| Y/e2/J2 | [10,15,9,8,15,9] | cY5=1,cY6=1 | betaY4=1,betaY5=0,betaY6=0 |
| Z/e3/J3 | [5,7,9,14,7,4] | cZ5=0,cZ6=0 | betaZ5=0,betaZ6=1 |

The supplied frame gives8<=L, J1=L, J2+1=J1 和 J3=J2. These give room for indices4/5 和 cuts through6 before any new width bound. The canonical source fields supply admissibility separately for X,Y,Z. Their exact modes are nongrowing/growing/nongrowing. Each emitted coefficient is rewritten through its original complete map.

The X index4 cell has target9, ordinary/reflected inlets1/1. Its quotient 和 emission equations force X4=14,cX5=1,betaX5=0. The SAME next cell has target11 和 inlets1/0, forcing X5=5,cX6=0,betaX6=0.

The Y cells share all intermediate ports. Let x=Y4,y=Y5,lo=cY5,b=betaY4,bi=betaY5,nextLow=cY6,nextBack=betaY6. The first equation gives x+b=6+10lo. Iflo0, its true quotient forcesx6,b0; the next cell then requires y+bi=10nextLow-1 while nextLow=floor(y/10), which is impossible. Thuslo1,b1,x15. The next cell now has nextLow=floor((y+1)/10), givingnextLow1,y9,bi0; its reflected quotient then givesnextBack0. The stored equality n0=betaY4 suppliesn0=1. No independent carry assignment is introduced.

The Z cells then have targets15/9 with true inlets1/0 followed by0/0. They force Z4=7,cZ5=0,betaZ5=0 和 Z5=4,cZ6=0,betaZ6=1. The final reflected1 remains explicit.

The input six-prefix excludes L8/9/10 by true reflection pairs3/4,3/5,4/5. At L11 its center coefficient5 would be11, but columnSum at the true center is even. ThereforeL>=12. Only after all ports 和 six-prefixes are derived does the proof use this bound. IfL12, the SAME Y width is11 和 Y5=9 is an odd true center. IfL13, the SAME Y width is12 和 cY6=1 conflicts with betaY6=cY6=0. ThusL>=14. No earlier port derivation depends on either improved bound.

## Contract 和 source ownership

SevenStepFrame has exactly26 parameters. The public theorem has28 explicit arguments after history 和 rowPrefix. PreviousColumnRow contains the canonical source at the existing predecessor clock, exact nextWidth, full pointwise nextColumns map 和 true endpoint carry. The theorem does not assume a new age or select another canonical row.

The full frame remains intact, including e4 through e7 和 p,z,r,n4,a,b,c,n7. The proof constructs no frame, does not claim an Original9 supply, 和 does not exclude the u2 branch. Its thin Original9 attachment remains a separate owned task.

Source548575a4c343217174f34d8cf4f109daeffe7618 is P196.Actual196TwoFourteenOuterFirstRows. It imports the distinct coexisting P196.Actual196TwoFourteenOuterAncestry source0519302b2e3985227d3747e9f570c7680c7b1a7d. The namespaced public declarations are disjoint. Source857e5ee638bda6634454cb8276769d4abd508307 is OuterMiddleRows. This review matches these literal bodies; it does not infer a new native acceptance from their labels.

## Full audits 和 inverse

Public1/28, imported20/89/14-body 和 combined21/117/14-body are exact. Every complete public binder/result is compared to the selected source. Every imported declaration is checked at its exact owner offset 和 namespace. The body assertions include PreviousColumnRow, SevenStepFrame, all three used port predicates, the full admissibility/column definitions 和 exact carry/segment recursions. Their21 axiom queries are source code only.

Both recursive definitions use the authenticated owning namespace. The same carry-recursion text elsewhere in Foundation is not substituted. In particular, the selected frame assertion uses DecimalDigits.carry in both recursive positions and in its axiom query; it needs no FoldedDecimal.carry alias. Foundation only opens DecimalDigits inside FoldedDecimal and does not define/export that alias. Root's separately identified inherited FoldedDecimal.carry problem in mixed/g3 audits is outside this selected frame audit and is recorded separately without changing any source. Own namespace opens precede the assertions; FiveTwelveGrowingPorts is explicitly imported into audit scope.

The inverse adds one exact12000-byte source file 和 removes only that same identity. All5 copied private adapters match donor7a2804d4e1583e80c2045d0425d6fddbf0ab1a4f literally. Existing source/provider files are not modified.

## Verification evidence 和 limits

342/342 independent pure-JavaScript source/API/body/inverse/custody comparisons pass, with27 independent mathematical/scope topics. The initial341/342 reviewer run is preserved. Its sole mismatch compared a {body,identity} input object with a complete member containing extra path/publication fields; the corrected predicate compares exact body 和 identity. Candidate bytes never changed.

All14 author members 和 six embedded owner bodies were whole-read/hash-checked; the distinct051930 source was separately whole-read. No host, Lean parser/compiler/kernel, native gate, provider replay, finite scalar enumeration, ref update or budget action occurred.

## Full original public contract

```lean
theorem seven_step_six_columns_refinement
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (rowPrefix : wordPrefix (columnSum d L) 6 = [2,14,11,17,9,11]) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
    wordPrefix (columnSum d L) 6 = [2,14,11,17,9,11] ∧
    14 ≤ L ∧
    wordPrefix (columnSum e1 J1) 6 = [1,7,5,18,14,5] ∧
    wordPrefix (columnSum e2 J2) 6 = [10,15,9,8,15,9] ∧
    wordPrefix (columnSum e3 J3) 6 = [5,7,9,14,7,4] ∧ n0 = 1 ∧
    carry (columnSum e1 J1) 5 = 1 ∧
    carry (columnSum e1 J1) (J1 - 5) = 0 ∧
    carry (columnSum e1 J1) 6 = 0 ∧
    carry (columnSum e1 J1) (J1 - 6) = 0 ∧
    carry (columnSum e2 J2) 5 = 1 ∧
    carry (columnSum e2 J2) (J2 - 4) = 1 ∧
    carry (columnSum e2 J2) 6 = 1 ∧
    carry (columnSum e2 J2) (J2 - 5) = 0 ∧
    carry (columnSum e2 J2) (J2 - 6) = 0 ∧
    carry (columnSum e3 J3) 5 = 0 ∧
    carry (columnSum e3 J3) (J3 - 5) = 0 ∧
    carry (columnSum e3 J3) 6 = 0 ∧
    carry (columnSum e3 J3) (J3 - 6) = 1
```

The full source proof, all original owner declarations 和 each audit body are preserved in the review input carrier. Larger-width supplied frames, deeper residuals 和 the actual original196 exclusion remain open.
