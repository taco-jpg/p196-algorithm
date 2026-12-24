# Independent source and expanded-type review: TenNine Scalar1

Review status: PASS at the source/API level. No native compilation, kernel replay, or acceptance is claimed. The theorem remains SOURCE_ONLY until the designated cohort supplies actual Lean evidence.

Reviewer: history_bridge, independently reviewing root92's frozen source under the parent assignment. Physical coverage remains owned by frontier_selection. No source edit or additional native gate is introduced.

## Exact reviewed inputs

- Source commit: 0b7538fe70be2705186c6a9dbedb90549932d7f1.
- Source file: OuterElevenTenNineSixthScalar.lean.txt; 2399 bytes; SHA256 e9f643ef9e6c66cb68cb44f80662af308e16a5a4ea38dc4f492ab1ac4fcfe01b; Git blob 83ccce05c1f801d15b6b6e87d5f690c7cbcb595d.
- Expanded audit: ImportedAuditScalar.lean.txt; 775 bytes; SHA256 f72042d5f438f0420c3ba4c2f9e8bbd443b38fd5cfaefb2320b136ff58df931d; Git blob 8835ad956d129f5c810f02cc93fdb0267d48c4e5.
- Argument file: SCALAR_ARGUMENT.md from the same immutable commit.
- Import: the already accepted OuterElevenThirdColumn module.
- Sole public endpoint: P196.Actual196NongrowthAdjacency.OuterElevenTenNineSixthScalar.sixth_support.

## Statement and literal carry checks

SixthData has ten explicit Nat arguments, twelve conjuncts, and no hidden independently selected history. Its first emission is exactly
`y = (x + 1) % 10 + (x + hn) % 10`.
The first incoming low carry is literal1 even though the preceding U entry is9. The next emission uses low0, and the final emission uses low r/10. The two explicit cases restrict r to18 or9. Thus the definition retains low100 or101; it does not incorrectly substitute a fresh ThirdData whose low U carry would be9/10=0.

The first reflected carry equation is0=(x+hn)/10. The remaining equations retain the actual current high carries k,j and the next high bits hn,kn,jn. All three next high bits are explicitly bounded by1, and x,y,v are explicitly bounded by18. No bound on r is needed separately because hcases fixes it.

The CaseA premise is only r=18 and k=0; it does not silently require j=0. CaseB requires r=9, k=j=1 and9<=w. That last inequality is a real extra premise to be supplied by physical coverage, not a consequence assumed without a hypothesis.

## Proof-body check

The rcases destructuring matches all twelve conjuncts in their declared order. The first division equation gives x<=9. The x=9 case is retained in the conclusion.

For x<=8, both first-step remainders can be replaced by their arguments, giving y=2x+1+hn. In CaseA the k=0 equation forces y+kn<=9, hence x<=4. All five resulting Nat values are present in the support.

In CaseB, k=1 and kn<=1 give y>=9. The y=9 branch gives x=4. Otherwise10<=y<=18 and y+kn<=19 justify both remainder rewrites in the equation for v. The j=1 equation gives v>=9. If v=9, the linear equations and bit bounds force x=6. Otherwise10<=v<=18 and v+jn<=19 justify the final two remainder rewrites. Since r=9, the `change` command's elimination of r/10 is definitionally valid. The explicit9<=w bound then forces x=8. The retained possibilities are exactly contained in[0,1,2,3,4,6,8,9].

Each arithmetic step uses constant division/modulo or linear Nat arithmetic already handled by the imported omega tactic. There is no variable multiplication, unsupported by_contra tactic, custom axiom, sorry/admit placeholder, native_decide, or altered imported theorem.

## Expanded audit and remaining boundary

The audit expands all twelve SixthData conjuncts verbatim and has the identical two-case premise and literal eight-element conclusion. It applies all ten Nat arguments and both hypotheses to the fully qualified endpoint in the same order. The abbreviation unfolds definitionally, and all explicit binders are used. Its single axiom print targets the same endpoint.

No concrete mathematical, API, or Lean elaboration defect was found by this static review. Actual compilation remains the decisive check. The physical proof must still bind these scalar arguments to the SAME predecessor and target rows, supply low carries1,0,r/10 at the sixth edge, prove the two-case coverage, and derive the CaseB Q5 lower bound from the actual reflected carry. This review does not claim those physical obligations are solved by the scalar alone and does not claim a proof or disproof of P196.
