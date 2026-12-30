# X07 four-pair ancestry filter and continuation searches

**Decimal existence: UNDECIDED.** Publication of the completed continuation at the user's explicit request, based on `9959500fc224934d808725feff52f5175b6bdf1d`. No new decimal witness, indefinitely repeatable return, or Lean proof.

## 1. Existing results reused

The [X07 quotient identity](scalar-repunit-quotient-renewal.md), [three-addition return classification](repunit-quotient-three-step-return.md), and [eleven-addition construction with its nonrestart theorem](repunit-quotient-eleven-step-exponent-doubling.md) are existing work. The present computation extends the existing per-prefix inverse test to the complete four-pair graph. The earlier five-step landing encountered by the solver was identified as a duplicate; no new-family claim attaches to it.

The symbolic integer search imports the existing N29 `geometric_checker.py`. Its polynomial soundness machinery receives no new-format credit here.

## 2. Complete four-pair computation

**COMPUTED.** Let

\[
F(q)=q+1+R_m(10^m-q),\qquad m=\operatorname{digits}(q),
\]

where \(R_m\) reverses exactly \(m\) padded decimal digits. For a guarded charge-two quotient, put \(A=10^m-q\). With digits indexed from the units end, retain

\[
r_i=A_i-A_{m-1-i},\qquad 0\le i<4.
\]

The state set contains every tuple in

\[
V=\{-8,\ldots,9\}\times\{-9,\ldots,9\}^3.
\]

The exclusion of \(r_0=-9\) follows from \(A<9\cdot10^{m-1}\): a charge-two quotient cannot equal a power of ten.

### Transition semantics

If the quotient length grows by \(g\in\{0,1\}\), its new complement satisfies

\[
A'=A-R_m(A)-1+9g\,10^m.
\]

The low four digits therefore follow subtraction with initial borrow one. The high four digits admit either incoming borrow from the unrepresented interior. The outgoing high borrow determines \(g\). For \(g=1\), the extra leading complement digit equals eight, shifting the retained high block by one place.

This defines an exact finite relation for the **relaxed outer-prefix rules**. It does not enforce the compatibility of the unrepresented interior across time. Every genuine guarded transition with disjoint retained pairs maps to an edge; the converse need not hold.

### Exhaustive result

| Quantity | Value |
|---|---:|
| Valid states | 123,462 |
| Edges labelled by growth and inner borrow | 246,924 |
| Distinct directed source-to-target edges | 185,193 |
| States with arbitrarily deep graph ancestry | 47,980 |
| Strongly connected components among those states | One |
| Largest finite predecessor depth outside the surviving set | 20 edges |

No state cap or random sampling applies to this graph computation. Starting from \(C_0=V\), the repeated-image sequence \(C_{j+1}=\operatorname{Post}(C_j)\) reaches its fixed set at \(C_{21}\).

**Safe pruning premise.** At least **21 preceding scalar guarded transitions**, with **every represented quotient width at least eight**, force the final prefix into the surviving set. Four disjoint mirrored pairs are required at every represented state. A prefix with finite ancestry depth 20 remains possible after only 20 transitions.

This statement applies along the guarded scalar phase, not across an unprotected bridge. Survivor membership supplies neither compatible full decimal words nor a physically repeatable return.

### Independent validation

The implementation removes zero-indegree states, then computes strongly connected components. The independent audit instead uses individual subtraction columns, repeated images of the full state set, and separate forward/backward reachability traversals. It also compares every valid target under both growth choices with the existing `renewal_identity.py::previous` implementation: **246,924 comparisons, zero mismatches**.

Compact observed results: [prefix_audit_result.json](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/prefix_audit_result.json). The complete graph JSON is generated on demand rather than committed.

## 3. Return-synthesis record

The decimal models normalize actual carries, require the first addition to exit the guard, exclude intermediate palindromes, and require a first guarded return **at the selected target exponent**. Earlier guards at other exponents are not globally excluded. Source core membership at small widths is a design restriction; the 21-step necessity does not automatically apply to every such source.

**COMPUTED — recorded finite solver outcomes.** No independent UNSAT certificate replay or Lean certification was performed. An UNSAT entry concerns only its explicit finite formula. **UNDECIDED** entries are timeouts, not exclusions.

| Input exponent \(h\) | Target exponent | Bridge lengths | Additional restrictions | Recorded outcome |
|---:|---:|---|---|---|
| 14 | 15 | 4, 5, 7, 8, 9 | Three genuine prior guarded steps; integer model | All timed out, 30 s each |
| 14 | 15 | 4, 5, 7, 8, 9, 11 | \(r_0>0\), zero central difference, core4 | Length 5: existing landing; other listed lengths UNSAT |
| 16 | 18 | 5, 7, 8, 9, 11, 12, 13 | Same source restriction; known landing descendants excluded | Lengths 5, 7 UNSAT; remaining lengths timed out, 30 s each |
| 14 | 17 | 11 through 18 | Same source restriction; known descendants excluded | All timed out, 30 s each |
| 18 | 20 | 8, 10, 12, 14 | \(r_0>0\), gauge capacity at least eight, core4 | All timed out, 45 s each |
| 16 | 18 | 8, 10, 12 | \(r_0=0,r_1>0\), gauge capacity at least eight, core4 | All listed formulas UNSAT |
| 14 | 17 | 7, 11 | \(r_0>0\); clocks `1000100`, `10101001010` respectively | Both formulas UNSAT |
| 18 | 22 | 17 | \(r_0>0\); clock `10100010101010010` | Timed out, 60 s |
| 14 | 17 | 11 | \(r_0=0\); clock `11000100001` | UNSAT |
| 18 | 22 | 17 | \(r_0=0\); clock `11000100010101001` | Timed out, 60 s |

Every fixed-clock row additionally imposes core4 membership, gauge capacity at least eight, and exclusion of the known three-step landing descendants.

For equal-outer exits, the first two growth bits must be `11`: the first exit begins in one and ends in nine. The additional tested clocks beginning `10` are incompatible controls only, not meaningful coverage of that route.

Eight available symmetric digit increments suffice for the residue adjustment used by the model. This capacity restriction is sufficient, not a complete characterization of realizable source words. Earlier midpoint-zero models omit general interiors; positive-outer models omit equal-outer exits.

Two early loaded solver versions were reconstructed from subsequent recorded edits. Their immutable reproducer filenames, original execution commands, reconstruction disclosures, hashes, and exact predicates appear in [attempt_manifest.json](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/renewal_synthesis/attempt_manifest.json). Recorded outcomes appear in [recorded_outcomes.json](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/renewal_synthesis/recorded_outcomes.json). Reproduction commands use the named immutable files, not a later edited source.

## 4. Other completed constructive attempts

**COMPUTED — bounded searches, no all-time exclusion.**

- Short-quotient reset target: initial \(q\equiv2\pmod9\), \(0<q\le99999\), at \(h=14,16\); follow the genuine guarded phase, then search at most 60 exit-inclusive additions for a larger exponent with the same or another short quotient. No such return was found.
- New-return target after long guarded ancestry: initial \(q\equiv2\pmod9\), \(0<q\le999999\), at \(h=29,30,32\); inspect at most 80 exit-inclusive additions for a first new guarded return, discarding known shortest-return descendants. No new bridge was found.
- Exact quotient-template search for \(q=A10^r+b\): normalized \(1\le A\le1000\), \(10\nmid A\), \(|b|\le1000\), charge two. The recorded finite graph contains 200,100 states; no cycle contained in this box was found.
- Exact complete-integer symbolic search from the existing family \(N(H)=(100H-1)11H\), \(H=10^r\): no shifted-parameter cycle was accepted in 80 symbolic transitions. This search crosses failed guards using the existing N29 checker. It is not an infinite-orbit claim or a new survival result.

The symbolic driver supports sparse polynomials with terminating decimal rational coefficients. Automatically inferred templates use literal blocks and zero/nine runs; general nontrivial periodic words remain outside that automatic canonicalizer. Independent integer controls covered 120 reversal/materialization comparisons. Details: [recorded_outcome.json](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/quotient_dynamics/recorded_outcome.json).

## 5. Reproduction and remaining obligation

Dependencies are pinned in [requirements.txt](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/requirements.txt). From the repository root:

```sh
python3 calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/prefix_core.py
python3 calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/prefix_audit.py
```

Run solver-manifest commands from `calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/renewal_synthesis/`. Run symbolic commands from its parent directory. The old X07 inverse test and N29 checker are imported from their existing repository locations.

The remaining constructive obligation is an actual finite decimal return family whose output supplies another valid input indefinitely. None of the recorded outcomes closes that obligation.

Publication validation rebuilt the graph and repeated the independent audit after the path changes. Both passed; the official changed-file verifier reported `ALL CHECKS PASSED`, and the workflow regression reported `U44_ALERT_CHECK_TESTS_PASS`. No Lean file changed. Exact validation scope: [publication_validation.json](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/publication_validation.json).
