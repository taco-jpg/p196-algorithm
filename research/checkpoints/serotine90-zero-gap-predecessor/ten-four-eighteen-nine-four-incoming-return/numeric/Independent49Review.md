# Independent source review: actual 10/4/18/9 four-incoming wrapper

## Verdict

PASS_SOURCE_ONLY_NATIVE_PENDING: 49 independent checks pass; no correction is required.

Selected source: 9def1a1d05539485c0b9be0ab77c56e2e12e5493, 6,219 UTF-8 bytes.
Author packet: ee226510de547a368444dae4eab5f0656103c3f5.
Module: P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn.
Reviewer: /root/strip_states_review.

This review covers the new numeric/orbit wrapper, full result definition, imported audit, exact API bindings, 和 complete reversible derivation. The existing raw d227 scalar/profile proof 和 separate one-step bc233 proof were not re-reviewed. Their completed source peers remain the authority for those proof bodies. Every pending dependency retains its pending status.

## Frozen artifacts

| Artifact | Exact Git blob |
|---|---|
| Source | 9def1a1d05539485c0b9be0ab77c56e2e12e5493 |
| Full API | 0c905c8ddd33070cd6047a5d06ba0b26b62d78b3 |
| Literal full types | dca1d2617ad13043e4fc77446509147fbf3bffa9 |
| Full imported audit | c68bc3bfa1f24c3e24dc9f6b81bd691ec49e54e8 |
| Complete inverse | 2e5971250e8d75eab38883f4cc69cd7631be3ac6 |
| Canonical transport template | c8a134c5df7edfaabdff0fee1f19da5234481f80 |
| Raw full23 parent | d227c29e8c35dca0dee762da684d0b71e40367e7 |
| Raw parent API | 5dfcd543d4309854e065f734154acf2351dd90b0 |
| Raw parent reviewed index | 2b20eb218c8afd89fa9273d7cbbbc4d2bc49c8de |
| Accepted Foundation source | 8a865176625283648a8a20dd2411ed77670eb0a2 |

Each selected packet text was fetched by exact Git blob. The independent executable input retains the actual text used for the comparisons.

## Complete public statements

Both endpoints retain ten explicit arguments. The exact source headers are:

```lean
theorem four_reverse_add_ten_four_eighteen_nine_return
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming n d L

theorem actual196_ten_four_eighteen_nine_return
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming (orbit 196 (k-4)) d L
```

The numeric premise is a positive actual starting value n, the caller's canonical representation of orbit n 4, target width at least four, 和 the four paired coefficients 10/4/18/9. It supplies no arbitrary prior digit representative, clock, or ancestor-width hypothesis.

The actual196 premise is the supplied canonical d/L at orbit196(k), the same width/prefix, 和 the explicit existing bound 4 ≤ k. No additional age or ancestry assumption appears.

## Complete result 和 witness correspondence

The result contains eight existential variables: four canonical digit functions a/b/c/v 和 their widths A/B/C/V. Its seventeen fields comprise four canonical statements, four admissibilities, four width joins, four full finite pair-row joins, 和 the unchanged complete raw correlated return.

| Row | Genuine numeric state | Actual196 time under n = orbit196(k−4) | Width join | Full finite join |
|---|---|---|---|---|
| a / A | orbit n 3 | k−1 | nextWidth(columnSum a A,A) = L | supplied d/L = emitted a/A |
| b / B | orbit n 2 | k−2 | nextWidth(columnSum b B,B) = A | emitted b/B = a/A |
| c / C | orbit n 1 | k−3 | nextWidth(columnSum c C,C) = B | emitted c/C = b/B |
| v / V | n | k−4 | nextWidth(columnSum v V,V) = C | emitted v/V = c/C |

The API's seventeen output types 和 bindings match the literal definition, including its asymmetric nearest-target orientation. The final constructor preserves all twenty-five entries: eight witnesses followed by seventeen proof fields. No correlated carry clause is discarded by specializing the raw result.

The exact full result definition is:

```lean
def CanonicalFourIncoming (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
  ∃ a A b B c C v V,
    Canonical (orbit n 3) a A ∧
    Canonical (orbit n 2) b B ∧
    Canonical (orbit n 1) c C ∧
    Canonical n v V ∧
    Admissible A (columnSum a A) ∧
    Admissible B (columnSum b B) ∧
    Admissible C (columnSum c C) ∧
    Admissible V (columnSum v V) ∧
    nextWidth (columnSum a A) A = L ∧
    (∀ i, i < L → columnSum d L i = nextColumns (columnSum a A) A i) ∧
    nextWidth (columnSum b B) B = A ∧
    (∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i) ∧
    nextWidth (columnSum c C) C = B ∧
    (∀ i, i < B → nextColumns (columnSum c C) C i = columnSum b B i) ∧
    nextWidth (columnSum v V) V = C ∧
    (∀ i, i < C → nextColumns (columnSum v V) V i = columnSum c C i) ∧
    FourIncomingReturn (columnSum v V) (columnSum c C)
      (columnSum b B) (columnSum a A) V C B A
```

## Canonical transport

The sole private helper canonical_step_pair_predecessor is byte-exact to the established source-reviewed canonical template. Its complete declaration identity is 61f2ed3a80bc7440a4ae1777edc1af3ed1a7444f. It is an ordinary local Lean theorem; no imported-private resolver or meta command is used.

The helper selects canonical digits only for the genuine positive predecessor n. NormalizationBridge.canonical_admissible supplies admissibility of that predecessor's pair row. FoldedDecimal.representation_next then constructs a canonical representation e of its actual step n.

The two decimalLength_of_canonical equalities identify nextWidth(columnSum a V,V) with the caller's L. Their direction is correct: the first equality is reversed, then composed with the supplied target's equality. The resulting hW rewrites both the new canonical representation 和 its full pair-row equation.

The helper applies same_width_step_eq_iff_pair_sums at the identical numeric value step n twice. The equality of the corresponding next numeric values is reflexive, so the theorem supplies equality of every paired column for the caller's d 和 the constructed e at the same width. Composing that equality with representation_next gives the complete supplied-target join. It does not replace d with e in the public result.

All nine cited public Foundation signatures were checked against the actual pinned Foundation source. Their existing proofs were not executed or reconstructed.

## Four internally constructed predecessors

The numeric proof invokes the helper exactly four times:
1. Positive orbit n 3 into the supplied target d/L.
2. Positive orbit n 2 into a/A.
3. Positive orbit n 1 into b/B.
4. Positive n into c/C.

The accepted orbit definition reduces each successive numeric boundary definitionally to step of the preceding value. The three orbit_positive calls 和 the original hn provide all four positivity hypotheses.

The inner joins hba, hcb, 和 hvc are precisely the symmetries of the helper's target-oriented joins. Each retains the complete destination interval. There is no extension to an unproved out-of-range index.

## Single full23 raw application

The wrapper calls four_incoming_ten_four_eighteen_nine_return exactly once, using:
- Pair rows in order columnSum v V, columnSum c C, columnSum b B, columnSum a A.
- Widths V, C, B, A.
- Admissibilities hvAdm, hcAdm, hbAdm, haAdm.
- Grouped width equalities hVC, hCB, hBA.
- Grouped full joins hvc, hcb, hba.
- The target-width proof transported through hAL.
- The four paired coefficients transported through the same hda.

The argument grouping agrees with the raw public telescope; no old interleaved width/row application survives. All twenty-three named arguments were independently matched.

For indices 0,1,2,3, hL : 4 ≤ L establishes the finite interval required by hda. The first three coefficient proofs use the reversed hda equality followed by the corresponding caller equality. The fourth explicitly rewrites through hda 3. The raw width premise is discharged by rewriting hAL 和 using hL. No source-width lower bound or selected clock is added to the caller.

The complete raw FourIncomingReturn is retained at the same four pair rows. Its lower width bounds, clock profile, 和 correlated oldest coefficients remain conclusions of the already-reviewed raw theorem.

## Actual orbit bridge

Under hk : 4 ≤ k, the subtraction identity k−4+4=k is valid. The proof reverses the exact accepted orbit_add 196 (k−4) 4 equality 和 simplifies only that time identity. It obtains:

orbit (orbit 196 (k−4)) 4 = orbit 196 k.

Rewriting this equality constructs hcan for the same caller-supplied d/L. Positivity of the genuine base orbit196(k−4) follows from orbit_positive applied to 196. The numeric theorem is then called with the unchanged width 和 four paired-prefix hypotheses.

The entire actual proof body is byte-exact to the previous four-step canonical template after the required callee rename. There is no hidden earlier-time assumption. The result records ancestors relative to the genuine base; orbit_add identifies their times as k−1, k−2, k−3, 和 k−4 under the same hk.

## Audit 和 elaboration review

Both imported examples repeat their complete unspecialized headers, full result types, 和 all ten ordered arguments. Each endpoint also has an unspecialized @ check 和 a full #print axioms audit. The source prints exactly those two public endpoints.

The import, namespace, options, 和 resource options match the intended source/template. The selected file contains exactly two public theorems, one local canonical helper, 和 one result definition. No sorry, admit, axiom declaration, native_decide, unsafe code, elab, or private-name lookup appears.

The remaining Lean elaboration/kernel checks are native obligations; this peer does not claim they have executed.

## Reversibility 和 reproducibility

All four complete file forward/inverse pairs pass:
- The selected source derives from c8a134 through exactly eleven stages 和 eighteen positions.
- The full API, type record, 和 imported audit each have one complete creation inverse.
- Total: fourteen stages 和 twenty-one positions.
- Every intermediate identity, selected full body, 和 reconstructed baseline is exact.

The eleven source changes cover the direct parent import/open, module namespace, documentation, complete raw result, endpoint names, second/third target coefficients, grouped raw application, 和 explicit hAL width transport. The canonical helper remains byte-exact.

The author's frozen pure-JavaScript verifier was independently executed on its exact saved input. All 41 author checks pass 和 reproduce byte-exactly as 6e9f27ec295edb1d2187395d20b8cfcea1c62697.

The independent executable adds a separate literal/interface/inverse review, producing 49 PASS checks. No scalar query, graph enumeration, numerical trajectory computation, accepted proof execution, or native compile was performed.

## Independent check inventory

1. Exact immutable index: PASS.
2. Exact immutable source: PASS.
3. Exact immutable api: PASS.
4. Exact immutable types: PASS.
5. Exact immutable audit: PASS.
6. Exact immutable inverse: PASS.
7. Exact immutable baseline: PASS.
8. Exact immutable rawParent: PASS.
9. Exact immutable author: PASS.
10. Exact immutable notes: PASS.
11. Exact immutable foundation: PASS.
12. Exact immutable rawApi: PASS.
13. Exact immutable authorVerifier: PASS.
14. Exact immutable authorInput: PASS.
15. Only reviewed raw parent imported; namespace exact: PASS.
16. Options unchanged; no proof escape or imported-private access: PASS.
17. Exactly two public theorems, one local helper, one result definition: PASS.
18. Exact full public header four_reverse_add_ten_four_eighteen_nine_return: PASS.
19. Exact four supplied paired coefficients four_reverse_add_ten_four_eighteen_nine_return: PASS.
20. Exact full public header actual196_ten_four_eighteen_nine_return: PASS.
21. Exact four supplied paired coefficients actual196_ten_four_eighteen_nine_return: PASS.
22. Numeric caller has only positivity, actual four-step target, width and prefix: PASS.
23. Actual caller preserves supplied d/L and only existing age-four guard: PASS.
24. Eight genuine canonical witnesses and all17 fields exact: PASS.
25. API field bindings and result parameter correctly instantiate both endpoints: PASS.
26. Complete local canonical helper is byte-exact donor: PASS.
27. Nine public Foundation signatures match actual accepted source: PASS.
28. Canonical helper chooses predecessor at same positive numeric value: PASS.
29. Canonical width comparison direction is nextWidth to supplied L: PASS.
30. Same numeric successor yields full supplied target pair row: PASS.
31. Exactly four internally constructed predecessor rows: PASS.
32. Orbit recursion supplies each exact step boundary definitionally: PASS.
33. Three inner joins are exact finite symmetries without extra row assumption: PASS.
34. Raw profile and full23 signature exactly preserved from reviewed parent: PASS.
35. Single grouped full23 raw application has exact ordered arguments: PASS.
36. All23 raw named binders map to those same rows and joins: PASS.
37. Target width and four coefficients use only same hAL/hda plus hL: PASS.
38. Final constructor retains all eight witnesses and seventeen exact bindings: PASS.
39. Actual time subtraction is guarded; explicit orbit_add direction correct: PASS.
40. Actual canonical hcan preserves original d/L exactly: PASS.
41. Actual proof is byte-exact established transport template after callee rename: PASS.
42. Complete imported example four_reverse_add_ten_four_eighteen_nine_return: PASS.
43. Complete imported example actual196_ten_four_eighteen_nine_return: PASS.
44. Audit import, source prints and example cardinality exact: PASS.
45. Dependency statuses remain source-reviewed or compiled-only where applicable: PASS.
46. Four complete file forward/inverses exact: PASS.
47. Source11 stages18 positions; metadata three complete creations: PASS.
48. Author41 pure-JavaScript checks reproduce exact saved bytes: PASS.
49. Index source/full10/10 and native-pending status exact: PASS.

## Scope conclusion

The selected wrapper is a faithful conditional necessary-profile attachment to four genuine canonical predecessors of the supplied numeric target. It makes no assertion that the paired prefix occurs, no independent realizability claim for its correlated alternatives, 和 no general P196 exclusion.

The raw d227 parent, inlet953e, 和 common clock f4de remain source-reviewed/native-pending. The 3d66 dependency retains its original215 compiled/FIRST-pending distinction. This review does not promote any of those statuses. The separate one-step bc233 module 和 frozen ten-target host remain unchanged.
