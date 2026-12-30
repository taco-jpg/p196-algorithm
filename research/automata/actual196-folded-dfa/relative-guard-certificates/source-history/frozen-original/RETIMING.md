# Exact final-layer retiming and a bounded safety-kernel DFA

## Status and provenance

**P196 remains open.** This continuation completes the final-layer and quadratic retiming obligations and proves additional theorems uniform in the observer size and all pair counts. It does not supply a concrete seed-accepting DFA or an unconditional all-time orbit invariant.

All **9 modules and 61 theorem endpoints** in [the new receipt](evidence/retiming628/receipt.json) passed strict Lean 4.19.0 compilation, independent same-object lean4checker replay, and imported type/axiom audits. The endpoint counts are **7 recovered endpoints** from Filter18Finite, **10 endpoints** in the formerly pending Filter18Band and Filter18Compact, and **44 new endpoints**. The older 30-module, 201-endpoint receipt remains unchanged.

The continuation resumes [the verified checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/8ce9f686d30d0af455a120af59f16ee839d58f9a) and [the released handoff](https://github.com/taco-jpg/p196-algorithm/tree/eaac907d738d6568bc8f1795e585871bf24583ed/research/checkpoints/relative-guard-196/handoff). The handoff's mathematical sources and credit remain with their original authors. Researcher 628 completed verification, supplied the missing quadratic-bound inequality, and wrote the new physical retiming, periodic escape, bounded DFA, original checker, and polynomial orbit/band consumers. Restaging the two unchanged handoff proofs adds only an end-of-file blank line; their verified byte identities are recorded separately.

This is an inactive research checkpoint on the existing PR #512 branch. No original definition, active Lean module, registry, toolchain, or axiom policy was changed. Repository-wide integration and catalog gates are not claimed.

## Parameters

For an original observer M with N states, define

- B = 60 N² + 2;
- p = commonPeriod B = B!;
- C = B² = 3600 N⁴ + 240 N² + 4;
- K = 11 p N.

The original DFA's positivity field supplies N > 0. The polynomial bound is the **starting pair count C**. The period p, route-length bound K, finite last layer, and DFA state bound still contain a factorial. No polynomial-time algorithm or practical search bound is claimed.

## Exact final-layer criterion

[Filter18Band](Filter18Band.lean.in) retains the handoff definitions without a mathematical change.

BandMask M P D H requires closure for every admissible physical input whose pair count is at least D **and whose successor pair count is at most H**. Safety is required at every pair count between D and H, inclusive. In particular, every same-count step at H remains subject to closure. This includes a route with counts 15 → 16 → 16 when H = 16. The statement does not bound the number of same-count steps.

CountConflict records a finite chain of original admissible physical steps joined at exactly the same pair count, learner state, and optional center, ending at a forbidden representative. Its terminal parameter is the final pair count, not elapsed time.

The exact theorem is:

```text
(exists P, P a u and BandMask M P D H)
    iff
not (exists b <= H, CountConflict M a u b)
```

The premise is D <= a. The theorem is band_iff; actual_band_iff specializes it to an actual orbit cell. It uses all admissible inputs and does not silently assume a guard. The terminal forbidden predicate is the original BadWord, including both of its cases.

## Polynomial retiming of physical transitions

[Filter18Compact](Filter18Compact.lean.in) completes the pending quadratic retiming argument. The missing step was the explicit inequality b*d <= b*b in the subtraction estimate; the original failed source and compiler diagnostic are preserved. The proof otherwise retains the handoff construction:

1. Choose a loop of length d with 1 <= d <= B within the first B prefix states.
2. Shorten the suffix while recording its position modulo d.
3. Insert the retained loop as needed, or delete it once when the shortened representative is just too long.
4. Preserve the exact first and last states and the original successor relation at every retained position.

The result works for every target m >= B² congruent to the source count modulo B!, even when m is smaller than the source count.

[Filter18Retiming](Filter18Retiming.lean.in) supplies the previously missing physical application. retime_physical preserves:

- admissibility in the original decimal semantics;
- the entire filter18 input cell;
- the input and output cells of the clocked original learner;
- the precise change in pair count.

The source needs at least B pairs. The target needs at least C pairs. The source and target counts must agree modulo p. The construction retains the optional center and the optional extra output letter through the existing physical reindex theorem.

CountArc M a e u v records an **unguarded** physical arc from cell u to cell v at exact pair count a with exact increment e. count_arc_increment proves e <= 1. For any a,m >= C with a congruent to m modulo p:

```text
CountArc M a e u v  iff  CountArc M m e u v
CountBad M a u      iff  CountBad M m u
```

These are count_arc_periodic and count_bad_periodic. They are uniform theorems about all physical representatives; no finite experiment is used to infer them.

## The entire maximal safe count mask is regular

[Filter18PeriodicEscape](Filter18PeriodicEscape.lean.in) defines

```text
CountEscape M a u := not (exists b, CountConflict M a u b).
```

The quantifier over the final count is unbounded. conflict_retime proves that an arbitrary finite conflict from count a ending at count b can be retimed to start at m and end at m+(b-a), provided a,m >= C and their residues modulo p agree. There is **no bound on the number of physical steps in this theorem**, and same-count steps on the final layer are retained.

Consequently, for every cell u and all a,m >= C in the same residue class:

```text
CountEscape M a u  iff  CountEscape M m u.
```

This is count_escape_periodic. Moreover:

- count_escape_closed proves closure under every original admissible physical step;
- count_escape_safe proves exclusion of the original BadWord;
- count_escape_maximal proves that every closed safe count-dependent mask on the same fixed observer is contained in CountEscape.

Thus it is the **maximal safe envelope** that is regular. The theorem does not assert that every safe sublanguage or every arbitrary supplied mask is itself regular.

## An explicitly bounded original DFA

[Filter18CountDFA](Filter18CountDFA.lean.in) constructs escapeDFA M on exactly

```text
countRegularSize N = (C+1) * (p*N)
```

states. Its state records a saturated count min(C,k), the residue k mod p, and the original learner state. Below C the terminal test uses the exact count. At or above C it uses C*p + (k mod p), which is at least C and in the same residue class.

The language theorem holds for every folded word w:

```text
(escapeDFA M).accepts w
    iff
CountEscape M w.pairs.length (cell M w).
```

The original Closed and Safe predicates hold unconditionally for this machine. If any closed safe count-dependent mask P on M accepts the literal seed, the specified escapeDFA M also accepts the seed and contains the entire P-language. The original regularize_count theorem supplied existence of some finite solution; this result supplies a named machine, a size bound, exact language semantics, and containment of every such mask.

**The final bits of escapeDFA use classical decision of CountEscape.** The construction is therefore a noncomputable mathematical definition at this stage. It is not a printed transition/final table with a demonstrated successful seed test. Seed acceptance is exactly the remaining condition CountEscape M 1 (cell M seed).

[Filter18BoundedCertificate](Filter18BoundedCertificate.lean.in) connects this same machine to the **unchanged original Boolean checker**:

```text
(exists raw rb,
  checkBooleanCertificate196 (booleanOfDFA (escapeDFA M)) raw rb = true)
    iff
CountEscape M 1 (cell M seed).
```

The Boolean conversion preserves the state count. bounded_boolean_of_count_mask derives the original finite certificate condition from any closed safe seeded count mask. decimal_of_bounded_count_escape gives the original Decimal196Conjecture from the remaining seed escape premise. None of these conditional statements establishes that premise for a concrete observer.

## Improved actual-orbit and finite-band bounds

[Filter18PolynomialSync](Filter18PolynomialSync.lean.in) uses arbitrary wide witnesses directly, rather than first making the enlarged pN-state observer cofinal.

Assuming the original universal statement that no finite closed safe seeded DFA exists, every actual clear time t with at least C pairs starts a synchronized conflict of fewer than K physical steps. Every switch preserves exact pair count, state, and center. This replaces the old starting threshold

```text
120*(p*N)^2 + 4
```

by C = B². The route-length bound remains K.

The existing actual-width estimate supplies the required count by time 8C. The unconditional seed-route equivalence therefore uses the horizon

```text
retimeHorizon N = 8*C + K.
```

The early-hit branch uses the actual orbit and does not assume a clear prefix.

[Filter18PolynomialBand](Filter18PolynomialBand.lean.in) replaces the finite last layer by

```text
retimeLast N = C + K - 1.
```

interval_crossing_at proves exact crossing of an arbitrary positive count cutoff from a safe finite mask, allowing repeated widths. polynomial_band_solution shows that a seeded safe BandMask through retimeLast suffices for existence of an original finite DFA, and decimal_of_polynomial_band concludes Decimal196Conjecture conditionally on that finite mask. no_finite_iff_polynomial_band gives the corresponding universal obstruction equivalence with this improved last layer.

Neither the all-size obstruction nor a passing finite mask has been furnished. Even a proof that all finite DFA certificates fail would by itself be a limitation of this proof method, not a disproof of the decimal conjecture.

## Verification and reproduction

The successful modules, in dependency order, are:

| Module | Audited endpoints | Origin |
| --- | ---: | --- |
| Filter18Finite | 7 | Recovered checked handoff; full fresh receipt |
| Filter18Band | 6 | Pending handoff; verified without mathematical edits |
| Filter18Compact | 4 | Pending handoff; missing multiplication bound supplied |
| Filter18Retiming | 8 | New exact physical application |
| Filter18PeriodicEscape | 7 | New arbitrary-conflict and safety-kernel periodicity |
| Filter18CountDFA | 9 | New bounded original DFA |
| Filter18PolynomialSync | 9 | New actual-orbit threshold |
| Filter18PolynomialBand | 7 | New exact finite-band bound |
| Filter18BoundedCertificate | 4 | New original Boolean-checker bridge |

For each module M the actual three stages were:

```sh
lean -j1 -s131072 -DwarningAsError=true -o M.olean M.lean
lean4checker -v M
lean -j1 -DwarningAsError=true AuditM.lean
```

The Lean version is 4.19.0, commit 6caaee842e94. The runtime checker binary is identified by SHA-256 in the receipt; its supplied toolchain file is leanprover/lean4:v4.19.0. The earlier checkpoint records upstream checker revision e11f65c651edd58d68ba260015d2bfde5102cd7f. This continuation reused the available checker binary and did not freshly rebuild its source.

Every successful audit contains both the imported theorem type and its axiom list. Every list is contained in propext, Classical.choice, and Quot.sound. All new sources were scanned for prohibited proof tokens. No sorry, admit, native_decide, custom axiom, or altered original definition is used.

The 29 original core objects were reused with matching source and object hashes. Eight missing original support objects were rebuilt from sources matching the old receipt; every resulting object hash also matched. The 30 accepted relative-guard objects and 11 auxiliary provider objects were restored and checked against their published hashes. They were not credited as new proofs or unnecessarily replayed.

[replay-retiming.py](replay-retiming.py) takes one or more directories containing those prebuilt provider objects, checks every digest, and recreates the new proof stages in a fresh directory. For example:

```sh
python3 replay-retiming.py --provider /absolute/provider/root \
  --lean /absolute/lean-4.19.0/bin/lean \
  --checker /absolute/lean4checker --verify-only
python3 replay-retiming.py --provider /absolute/provider/root \
  --lean /absolute/lean-4.19.0/bin/lean \
  --checker /absolute/lean4checker
```

Supply repeated --provider flags if the original P196, relative-guard, seed, width, low-safety, and exact-join objects are in separate roots. The previous README explains their pinned source locations. The new receipt records all required object identities. A provider hash mismatch stops reproduction.

Successful stage logs, exact failed source variants and diagnostics, audit sources, object hashes, and the original local command records are preserved under [evidence/retiming628](evidence/retiming628). The compressed object archive preserves the exact nine checked objects. [retiming-SHA256SUMS](retiming-SHA256SUMS) covers this new packet without changing the old manifest.

## Remaining mathematical obligation

A concrete observer M must still be supplied with a proof of CountEscape M 1 (cell M seed), or equivalently with a successful original checker certificate for the canonical bounded machine. The new work removes unrestricted count-mask complexity as an additional source of expressive power and makes the safe envelope and its finite state bound exact. It does not resolve the seed separation problem.

