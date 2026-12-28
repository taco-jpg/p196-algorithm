# Task44: complete actual [10,4,7,9] return frontier

**SOURCE ONLY — independent source review 和 native Lean checks are pending. P196 remains UNDECIDED.**

This packet continues the actual [10,4,7,9] terminal selected by Task41. It uses only the accepted Foundation 和 PrefixObstruction imports; it does not import the unaccepted Task41 module. The result applies conditionally to any SAME canonical orbit196 row with these four folded columns.

## Mathematical content

The first predecessor retains both possible widths. The NG alternative has prefix [5,2,3,9+5e], e≤1, low carry vector [0,0,0,0,e], high vector [0,0,0,1,1]. The G alternative has prefix [9,14,2+9a,7+9b], a,b,c≤1, low [0,0,1,a,b], high [1,1,a,b,c].

For the SAME NG alternative, the original parameter e continues through actual predecessors [2,11,1,4+3e] 和 [1,5,10,11+2e], at unchanged width. Both are forced NG using established literal private helpers. Their low/high vectors are [0,0,1,0,0]/[0,1,0,0,1-e] 和 [0,0,0,1,1]/[0,0,1,1,1-e]. The public conditional universally quantifies e under the SAME first predecessor's fourth-column equality, so it cannot silently select an unrelated witness.

The latter actual row has a G predecessor [10,4+9a,6+9b,5+2e+9c] with low [0,1,a,b,c], high [1,a,b,c,t], a,b,c,t≤1. The target width is at least8; width8 forces c=1 by central-column parity. All four canonical predecessor clocks, strict clock decreases, successor widths 和 full-column joins are explicit.

No local tuple is asserted to occur. These implications do not yet exclude the retained first-G family or terminal-G family.

## Three public endpoints

- actual196_one_five_ten_eleven_thirteen_incoming: complete growing terminal family, eleven arguments.
- actual196_ten_four_seven_nine_incoming: both first incoming widths, nine arguments.
- actual196_ten_four_seven_nine_return_frontier: complete parent classification plus its conditional SAME four-step history, nine arguments.

Namespace: P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier. API_BINDINGS.json preserves all four complete type maps. ImportedAudit.lean.txt uses the full explicit result types; it does not weaken them to an alias or an existence-only conclusion.

## Reuse 和 verification

Twenty private declarations are exact complete copies from Task43 source c6b70837e51d03fb0a1c9619579eb038e4d5c77c; PROVENANCE.json records whole donor 和 declaration pins. They receive no new mathematical credit. The terminal theorem's nine exact text frames record the change from the [1,5,10,15] family to the new parameterized family.

Seven new finite scalar diagnostics have35 satisfying local valuations 和 no counterexample. They were run once, are saved in full, 和 do not constitute a Lean proof. The source/API checker reports105/0, including all complete imported types/caller orders, twenty literal donors, both incoming branches, four actual joins, parameter preservation 和 exact terminal derivation.

Run the reproducible source checker with the complete pinned Task43 donor:

```sh
node check_source.mjs /path/to/Task43_DONOR.lean.txt
```

The current checked source contains no proof holes, new axioms, unavailable by_contra tactics, or unsafe evaluator. It remains outside the verified Lean build until independent review, strict compilation, official same-object replay 和 full imported type/axiom audit succeed. The native123 runtime repair is an independent task; this packet edits no workflow or runtime control.
