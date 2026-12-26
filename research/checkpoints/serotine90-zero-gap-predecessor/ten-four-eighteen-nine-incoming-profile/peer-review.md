# Independent incoming10/4/18/9 profile review

**Verdict: 37 PASS. No source correction. Complete ordinary Lean source/API review; native verification remains pending.**

Selected source: `953e2a9c29e662ca596912aa62629669be44cda3` (6,805 UTF-8 bytes).
Module: `P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile`.
Endpoint: `ten_four_eighteen_nine_incoming_profile`.

Author packet: `247dc84838d5bf4d7a094fda82adf8c2791ba5ad`.
API: `b42d3c0ef4b4b295065bef7f563e5d807201f4bd`.
Full type: `e6af40d063606ab80e81d987bdd98c20cc9b17ce`.
Imported audit: `44217db861dfacb28c91dfe86d2ce7b529624a55`.

## Exact statement

```lean
theorem ten_four_eighteen_nine_incoming_profile
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 4)
    (h2 : nextColumns q L 2 = 18)
    (h3 : nextColumns q L 3 = 9) :
    4 ≤ L ∧ 9 ≤ L ∧ carry q L = 0 ∧
    q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 9 ∧ q 3 = 4 ∧
    carry q 1 = 0 ∧ carry q 2 = 0 ∧
    carry q 3 = 0 ∧ carry q 4 = 0 ∧
    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧
    carry q (L - 3) = 0 ∧ carry q (L - 4) = 1
```

The full eight inputs remain q, L, admissibility, target width at least four, 和 the four actual successor coefficients. Both source-width bounds are conclusions. All fifteen returned conjuncts retain their exact order 和 proof bindings. The imported example repeats this complete type 和 applies all eight arguments.

This is a necessary profile for the SAME supplied row. It asserts no predecessor existence, numeral occurrence, actual196 membership, earlier time, or whole-conjecture exclusion.

## Independent proof assessment

Write c_i = carry q i 和 h_i = carry q (L-i). Admissibility supplies the coefficient bound q_i ≤ 18, exact reflection symmetry, 和 the accepted carry bound c_i ≤ 1 at every in-range cut. The terminal carry therefore splits into the genuine growth 和 nongrowth cases.

### Growing case, including L = 3

Target width at least four gives L+1 ≥ 4 in this branch. The proof derives only 1 < L 和 2 < L. No use of source column3, no assumed L ≥ 4, 和 no hidden extension of the finite word occurs.

The accepted overflow-outer identity gives:

```
10 + 10*c_1 = q_0 + 1.
```

Together with q_0 ≤ 18 和 natural-number nonnegativity, this forces q_0=9 和 c_1=0. The reflected transition from h_0=1 then forces h_1=1.

The exact delayed digit at column1 is (9+h_1)%10=0. Hence output4 gives q_1%10=4. The next reflected equation is (q_1+h_2)/10=1, with h_2≤1. Since q_1≤18, the only value is q_1=14. The low recurrence gives c_2=1.

The actual column2 equation becomes:

```
(q_2 + 1)%10 + (14 + h_2)%10 = 18.
```

The first summand is at most9, while the second is at most5. Their sum is at most14, contradicting18. This argument remains valid at source width3 because both source columns1 和2 are active.

### Nongrowing case

The original target-width premise now gives 4≤L, before column3 is used.

At every reviewed cell the incoming low cut 和 reflected cut equal0. The reflected quotient equation gives q_i+h_(i+1)<10. The exact emission thus reduces to 2*q_i+h_(i+1), where the next reflected cut is either0 or1. Output parity determines that cut, then the coefficient.

| Column | Actual output | Incoming low/high | Forced q_i | Next low | Next reflected |
|---|---:|---|---:|---:|---:|
| 0 | 10 | 0 / 0 | 5 | 0 | 0 |
| 1 | 4 | 0 / 0 | 2 | 0 | 0 |
| 2 | 18 | 0 / 0 | 9 | 0 | 0 |
| 3 | 9 | 0 / 0 | 4 | 0 | 1 |

Every low recurrence is explicitly changed to its concrete quotient before the known coefficient/carry equalities are rewritten. Every reflected subtraction L-1-i is normalized to L-(i+1). The final source does not retain the unequal syntactic atoms that caused earlier unrelated Omega failures.

These are direct checks of the four stated identities 和 their uniqueness from the displayed parity equations. No candidate enumeration, graph, row census, or accepted-proof replay was performed.

### Source width at least nine

The proof has c_0=c_1=c_2=c_3=c_4=0 和 carry q (L-4)=1 for the SAME carry function.

If 4≤L≤8, then L-4 is exactly one of0,1,2,3,4. Each case rewrites the actual reflected carry to one of those zero low cuts, giving a contradiction. Thus9≤L. The proof covers all five short widths, not merely one representative width or an independent abstract high-carry variable.

## Accepted API 和 elaboration checks

The sole import is accepted Foundation source `8a865176625283648a8a20dd2411ed77670eb0a2`. Nine exact public declarations were read 和 compared with the complete pinned source:

- carry 和 Admissible;
- carry_bounded 和 nextWidth;
- next_column_overflow_outer;
- folded_carry_transition;
- folded_delay_update;
- folded_emission_no_overflow;
- folded_emission_overflow.

The admissibility projections used for coefficient bounds 和 symmetry match their actual declaration order. Every public call retains the actual q, L, active-index proof 和 clock equation.

The growing hd0/hd1 equalities normalize the delayed indices before reuse. The nongrowing ht0..ht3 和 he0..he3 statements normalize the reflected indices 和 known low cuts before arithmetic. The five concrete low recurrence proofs reduce to numeral quotient equalities. The final width proof uses ordinary by_cases, rcases, simp 和 omega.

No private imported constant, elaborator adapter, unsupported by_contra tactic, custom axiom, unsafe definition, native_decide, sorry, or admit occurs. Options 和 all source/audit boundaries remain ordinary Lean syntax. Source review does not substitute for compilation; native acceptance is still pending.

## Complete saved verification

| Record | Git blob | Bytes |
|---|---|---:|
| Independent verifier | `799f7f11f026fd82a63915db0465b121c085c3bb` | 14276 |
| Complete literal input | `5e5f948991ed66bd8394fab315f226075773130b` | 621098 |
| Independent37 mechanical result | `7b8502e198684d47af03e917dfa8a6ef5aadbf0d` | 17791 |

The four-file creation inverse `f051b52d2485fa49029402bb74e19e5d0297f965` passes every complete forward/reverse equality for the source, API, full type 和 audit. All selected files match their complete after-bodies.

The author's34-check result `bd477ff67d2f4061d57bbb5922ddd3c3641247db` reproduces exactly from verifier `87810abfa5fa2fe37c10f6341b92ae2034e6bc2a` 和 input `8c715390468281af24bc25bfb6a6bc01525f3b2c`.

All independent artifacts were saved as immutable Git blobs 和 read back exactly. No source edit was needed. No Lean execution, accepted-proof replay, provider request, binary/artifact acquisition, workflow activation, or ref mutation occurred.
