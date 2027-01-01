# Asynchronous physical timer contacts and affine-cell closure

2026-12-31 Pacific. **No all-time decimal Lychrel witness.** All new JavaScript computations and the paper arguments below are source-level mathematical evidence. The new Lean sources have NOT been compiled or kernel-replayed. Existing original providers retain their own verified status. No source is activated in the main Lean build.

## Exact source binding and center convention

Original `MultiwallRechargeEndpoints` blob 75932ab0c391ae32e8d3db6969a8e54d49e7dc61 defines P0, W0, Wr, Wc and the recharge exit A139/M139/S139. Original `MultiwallTimerData` blob 00298c7ccb28fc8f200d6d7bc48d21e7c1891b78 defines seed. Original `MultiwallVariableRecharge` blob 87e27f3ba74ead9ea356c56bf2a35c228d9e5426 supplies thick and the synchronized recharge, independently kernel-verified in the [provider checkpoint](../multiwall-variable-recharge/README.md). Original `MultiwallCutMacro` blob 68c422c70fd640346ec6eb57060d3cf16dd856ec supplies Valid and step_of_valid. All operation semantics are unchanged.

Important convention: the JS affine engines store the literal middle decimal digit. Original Lean Word.center stores its **doubled coefficient**. Thus the verified recharge exit's `some 2` is literal digit 1, not digit 2. The corrected small-contact computation independently reproduces the complete original H=13,Z=7 endpoint at clock187 with literal digit1, every cap equal, and stocks 48+u,50+v. An initial target comparison incorrectly used literal 2; it was corrected and rerun. The original scout's recharge target has also been corrected (commit 695c61810ddcf7d1e323c295b805600693c2260e). No original theorem or source is altered.

## 1. Exact independent timer dispatcher (paper proof and Lean draft)

Use the genuine even original timer seed
```
P0 9^U W0 18^H Wr 9^V Wc 0^Z
```
with U,V>=15, H>=13, Z>=7. The accepted thick macro is a 24-clock SafePath, enabled when H>=19 and Z>=10, and sends (U,H,V,Z) to (U+6,H-6,V+6,Z-3).

Let k=min(floor((H-13)/6),floor((Z-7)/3)). For each j<k both enabling inequalities hold because H>=13+6k and Z>=7+3k. Induction using thick therefore gives the actual 24k-clock safe segment to (U+6k,H-6k,V+6k,Z-3k). The exit is in exactly one of the following two disjoint regions:

* H' in 13..18, Z'>=7 (high-first, includes simultaneous contact);
* H'>=19, Z' in 7..9 (zero-first).

The first region holds when the high quotient is no larger than the zero quotient. Otherwise the zero quotient is smaller by at least one, leaving H'>=19. This provides a complete variable-time first-contact dispatcher for **independent** stocks, not merely the prior synchronized family H=6k+13,Z=3k+7. Source-only `IndependentTimerDispatch.lean`, commit e1c7e588625cea0f3ccb49c9dfd7524852aa5903, drafts thick_repeat_independent and dispatch against original SafePath. Arithmetic controls: 119,072 stock pairs, all disjoint and covered. The proof above, not that finite enumeration, establishes the arithmetic partition.

## 2. New exact asynchronous births

`asynchronous_birth_endpoints.js` and its complete endpoint rows `asynchronous_birth_endpoints.json` (cb1aed4197cfdfd3732e0ddff42a05e32a797cff / de70e8704140e30fde64067d0dd13615042fdeda) give nine independent three-parameter all-width carry paths. Lower bounds are sufficient, not proved globally optimal. On each face U,V>=15 are independent. In high-first, H is the fixed residual and Z varies independently above the listed minimum. In zero-first, Z is the fixed residual and H varies above its minimum. The exact affine checker verifies every intermediate ordinary output's literal nonpalindromicity, no assumed calendar, and the actual center.

| Face | Other stock lower bound | Clocks | G clocks | Literal center | Output variable stocks (physical order) |
|---|---:|---:|---:|---|---|
| H=13 | Z>=23 | 171 | 43 | 0 | 18^(U+41),18^(V+39),0^(Z-22) |
| H=14 | Z>=23 | 171 | 43 | 0 | 18^(U+41),18^(V+39),0^(Z-22) |
| H=15 | Z>=24 | 183 | 46 | even | 18^(U+44),18^(V+42),0^(Z-23) |
| H=16 | Z>=24 | 183 | 46 | even | 18^(U+44),18^(V+42),0^(Z-23) |
| H=17 | Z>=24 | 183 | 46 | even | 18^(U+44),18^(V+42),0^(Z-23) |
| H=18 | Z>=26 | 195 | 49 | 0 | 18^(U+47),18^(V+45),0^(Z-25) |
| Z=7 | H>=45 | 171 | 43 | 1 | 9^(U+43),18^(H-43),0^(V+39) |
| Z=8 | H>=48 | 183 | 46 | even | 9^(U+46),18^(H-46),0^(V+42) |
| Z=9 | H>=51 | 195 | 49 | 8 | 9^(U+49),18^(H-49),0^(V+45) |

Each stock is separated by the actual fixed cap lists preserved in JSON, not concatenated as a bare stock word. High-first converts BOTH independent nines into new high18 while retaining the old terminal zero. Zero-first preserves the exterior nine and converts the inner nine to genuinely new zero before the old high disappears. These are alternate physical birth timings from the same original timer; they are not selectable controls during a deterministic orbit.

Two source-only original Valid certificate modules were generated for the H13 and Z7 branches with fixed absolute cut locations:

- HighFirst13.lean: U=39+u,V=39+v,Z=47+w,H=13. Cuts 53,210,340. 171 clocks. 184631 arithmetic checks, 516 independent direct integer row controls. Source commit a47c4e84391dd9719df8fe87ac340780eac93c1e.
- ZeroFirst7.lean: U=15+u,V=15+v,H=45+w,Z=7. Physical cuts 53,162,217, with parameter assignments u,w,v respectively. 171 clocks. 155903 arithmetic checks, 516 independent direct integer row controls. Corrected source commit 35de7e28c1d2aaa1c470639745279b9d0a23ddd3.
- Reproducer generate_birth_certificates.js corrected at 4a43adf40c1b231f9ae0d29d12a82f5ff1961f6d. The initial ZeroFirst7 source mistakenly listed cuts in parameter order 53,217,162 instead of physical order. This is fixed without exchanging parameter identities. The source-only original Valid/step_of_valid draft retains all real terminal equations, actual doubled center, and independently repeatable Walk cells. No compiler result is claimed.

## 3. Small-contact residuals and original calibration

The complementary finite residual worklist consists of 210 pairs: H=13..18 and Z=7..25, or Z=7..9 and H=19..50. This intentionally overlaps some cofinal cases. `small_contact_dispatch.js` (5f1d94558fd3a0eda559b56dd6a822d57b4e1097) and complete trace summaries (746bc136035d978b209407bc3cc26e9c7d51359d) retain U=15+u,V=15+v as two independent arbitrary stocks. All accepted symbolic advances are exact on this full orthant.

- 78 cases produce both new 18 and 0, including the exact original synchronized calibration. 77 other cases produce opposite extreme births with different caps.
- 105 cases produce both new 18 stocks.
- 27 cases have only one recorded birth before a symbolic length guard or the 300-clock horizon (20 guard stops, seven horizon stops). This is not an exclusion, and no unsafe stop occurred in these accepted small-contact symbolic segments.
- Only the original H13,Z7 branch matched the complete known recharge cap in the tested windows. Further cap renewal is open.

The earlier independent-stock continuation from each of the nine cofinal faces through 360 clocks (U,V,other stock>=320) found no exact return to any of six tested timer/relay/recharge target geometries and no same-slope full-run shape cycle. It is a scoped diagnostic of these exact families, not an impossibility result.

## 4. Piecewise affine contact cells and the one-counter limitation

`affine_contact_checker.js` (9aa26d9d2e4b358982f6f5e8fc3bc3d876145551) extends the prior affine checker to signed affine lengths on integer intervals and rays. It selects the exact arithmetic execution at the smallest parameter x, then intersects the interval with every branch guard. For a guard A+B*x>=0 with B<0, the greatest admissible integer x is floor(A/(-B)); B>=0 imposes no new upper bound when the guard is true at the initial point. Equality is two opposite guards. The next cell starts at the prior upper bound plus one. Thus the cells are disjoint and collectively cover the original integer interval; zero-length runs are omitted exactly, and each output is folded at its real halfwidth with the actual middle digit. A positive-length mismatched pair guarantees every output in that cell is nonpalindromic. The graph checker requires a total integer affine substitution into a target cell, exact row identity, all cells covered, and every reachable ordinary edge safe. This is a sufficient inductive invariant; a successful graph gives a finite seed by taking a positive first output.

123462 direct integer comparisons across 45133 cells, 12996 split input cases; negative unsafe graph control rejected. `relay_contact_graph.js` (0a21b341a5d494ea907dd781c59cd5021b1475b9) explores four named physical one-counter rays: 8000/5681/5644/4912 graph nodes, no closed graph. Clean dual-birth equal-stock ray has a literal palindrome at x=0,time11. Other rays retained safe edges to the stated exploration frontiers; this is not all-time proof.

**Structural reason not to restrict the next search to one counter:** suppose a finite graph of this form actually closes, with every reachable node an affine interval or ray, every ordinary edge safe, exact integer affine map, and a realizable positive starting row. An actual positive orbit increases strictly, so its decimal width tends to infinity. The finitely many bounded cells and constant-width rays have globally bounded width. Likewise, at each positive-slope ray all noncofinal branch cells have globally bounded width. Above the maximum of all those bounds, the orbit must therefore follow the unique cofinal branch in positive-slope ray nodes, and hence eventually follow a directed cycle. On this cycle the return parameter is a*x+b. If the source width is W(x)=A+B*x with B>0, then over T ordinary steps the width increases by between zero and T. Since the same return identity holds for all sufficiently large x, comparison of the coefficients gives B*a=B, so a=1. On the actual eventually cyclic trajectory width tends to infinity, so b>0. Raising the ray's lower bound to cover every cofinal guard produces a genuine fixed-time growing affine return. Consequently finite one-counter interval-cell graphs are not fundamentally stronger existence certificates than cofinal fixed-time returns. This paper argument does not exclude either certificate type. To model repeated variable-time depletion and regeneration without forcing a cofinal fixed-time cycle, retain at least two genuinely independent unbounded counters (or more general symbolic word structure).

For a d-variable single affine fixed-time return x->A*x+b on a full orthant with width slope row vector lambda>0, the same bounded-width-growth argument gives lambda*A=lambda. In particular A has bounded nonnegative integer powers (each column's weighted sum is fixed), and when each parameter contributes the same unit width its columns have exactly one 1 and otherwise 0. This constrains fixed-time transfers but not piecewise multi-counter contact switching. It is a necessary condition only.

## 5. Remaining decisive construction

Use independent timer dispatch and the new asynchronous births to find a safe contact-to-contact map whose endpoint returns to the actual timer/selector entry or to a closed multi-counter family. In particular seek a genuine 18/0-to-nine regeneration with a preserved independent reserve, rather than treating a repeated birth gate as an all-time return. Need exact cap identities after the second contact; no current endpoint closes that obligation. The finite one-counter graph approach cannot by itself bypass the cofinal fixed-time obstruction. Prioritize two independently varying clocks/stocks and the actual original CompleteStep port interfaces.

Serotine registration again rejected with AGENT_LIMIT; no agent displaced, no private message posted. Local lean and lake not available. All new Lean sources are draft, not kernel-certified. No claim of DecimalLychrelExistence, no altered original definitions, no nonstandard axioms introduced in the proposed sources.
