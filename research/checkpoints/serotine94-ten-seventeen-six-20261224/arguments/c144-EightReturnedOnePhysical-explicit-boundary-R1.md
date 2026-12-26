# EightReturnedOnePhysical: explicit boundary equalities

Status: SOURCE_ONLY_NOT_RUN. This is a repair of the observed second-module compilation failure in run 51980705990. It is not a native acceptance or a replay of any accepted theorem.

## Observed failure and fixed source

The failed source was 7cf995f9a9f371b0e2054cd5b88cb5b47433cad8, 7,943 bytes, SHA256 4d415f154be6c479eed84445f7c0f849d22392ce8034cfbb8aa6b8f4cda93701. The complete original readable compiler log is 095e0194604269a9e53b64b576b59ce91e99cd8d, 2,843 bytes, SHA256 cec0aa44be2d0ece44dff66056c91c63af99094b41bf6894eedf9e37633e544b.

The selected repair is 00831a236dd1c0e3c938a561a66435cb261cf446, 8208 bytes, SHA256 e61ec84b3c501814cc3d527318c8a4c792a425a8333a7b7dad0bf5792c128f09. It changes four recorded spans entirely inside the existing proof of physical_eight_returned_one_rows. No declaration, import, public hypothesis, public conclusion, predicate, audit, or resource setting changes.

The original log contains seven errors: the equality orientation at line 139, then omega failures at lines 143, 145, 147, 150, 160, and 167. No resource error is reported. The first raw module's successful compile/replay/audit was reported by the root from its original individual acceptance f14851a1a7b67978f57e12717a3f1a380388b4ca. That original intake is owned by the root; this repair does not rerun or manufacture its provider row.

## Boundary equality orientation

In the last ordinary P-column branch, the existing proof already has i+1=W 1 and W 1-1-i=0. The original symmetry fact, after rewriting with the reflected index and q 1 0=10, has type q 1 i=10. The diagnostic explicitly shows that symmetry.symm instead has type 10=q 1 i.

The repair uses symmetry directly. The source of the symmetry, the two rewrites, the last-column equality, and the original admissibility hypothesis remain literal.

## Explicit input correlation and five preserved cases

The retained raw return contains

```lean
(t 1).low=(s 1).high ∧ a 1+1=a 2+9*(s 1).high
```

at the same actual rows. Its existing projection is now assigned the explicit type

```lean
q 1 i+1=q 2 i+9*(actualState (W 1) (q 1) i).high
```

The five existing case projections are also given their explicit actual input types q 2 i=1, 4, 9, 2, and 3 in the original order. These annotations only beta-normalize the already supplied functions. They do not change the projections or introduce a new premise.

Combining q 1 i=10 with the correlation yields 11=L+9*h. For L=1,4,9,3, this has no natural-number solution for h. For the retained L=2 case, it gives h=1. The existing omega calls therefore receive the intended explicit arithmetic atoms. The raw cases, complete lower producer, Eleven elimination, and five physical cases are unchanged.

## Explicit next balance

The retained L=2 case already supplies ZBalance for the same next actual P state with balance 1. The repair assigns pb.2.2.2 its explicit type

```lean
(actualState (W 1) (q 1) (i+1)).delay.toNat+
  (actualState (W 1) (q 1) (i+1)).low=
1+(actualState (W 1) (q 1) (i+1)).high
```

This is the same state appearing in the existing nextLow and highZero facts. The original log's line-160 counterexample separated the lambda-applied delay from the explicit actual-state delay; the annotation removes that syntactic mismatch.

The unchanged boundary carry proof gives next high 0, and the unchanged raw next-low projection gives next low 1. The explicit balance then gives next delay 0. The original ZGC constructor is retained exactly.

## Existing margin and whole return

The call to the accepted nongrowing_high_margin supplier is unchanged. It uses the same actual J row at i+1, the same admissibility, and the same nongrowing/high1 case fields. It gives (i+1)+1<W 4. Together with i+1=W 1, the retained constructor concludes W 1+1<W 4.

The entire conditional-room proof remains literal. Its width condition is still conclusion-side. The final return still contains the complete raw result, complete accepted lower physical result, all current fits, the whole Zero lower result, all five retained physical cases, and either the next fits or the complete boundary alternative.

## Conservation and verification boundary

All thirteen public inputs and their order are unchanged. The complete full13 imported-type audit remains c2d5006e480f98a9edbad59214672a813618eae3, 1,087 bytes, SHA256 f36af66aa9414145d7048eaeb2b56734e36d8a26dcc0df208f6605f181af947a. Its single application and fully qualified axiom query remain literal.

The repair record embeds both complete source versions, all four exact forward/reverse spans, the entire original log and audit, the public type, all four unchanged predicate bodies, and the exact original supplier context. The complete forward and reverse transformations were checked. Deleting each complete recorded old/new span gives equal remaining strings: 7532 bytes, SHA256 dfcccbf8dbc1cd28743c21039c07c34d7f03812a1bb1f1d2e43dd47d160615b2.

Thirty-five author string, pin, API, diagnostic, and preservation checks pass. They are source-level checks only. Compilation, replay, and the imported-type audit for this repaired source remain pending. No local executor, accepted proof replay, archive/object payload, controller edit, native action, or ref change was used.
