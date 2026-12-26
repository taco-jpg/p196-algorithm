# Existing encoder modules and the remaining same-assignment gap

**Result:** both pending modules already contain useful direct results.
Their sources remain unchanged. Their current dependencies can be accounted
for without inventing another representation or enumeration theorem.
Neither module closes the actual caller's semantic label binding.
No new Lean module is added in this reconciliation.

P196 remains unresolved. This is a source-only dependency and mathematical-gap
assessment, not compiled acceptance or runtime admission.

## Exact existing modules

| Module | Exact source and source preparation | Existing source/API review | Current import boundary |
| --- | --- | --- | --- |
| NativeCanonicalCacheKey | 10,975 B; SHA-256 `7612c13424a7879858bd106e4bdbd6a4d4c1773a72b343e7d7d5c24c39d52e40`; commit `b36f32f2f357727778b045df5bd4c5a46e70d44e` | Root `4d2cb210c3f135321976e1460ef6292f23617e7f`; original 151 comparisons adopted without replay | 34 accepted + repaired CacheTrace pending = 35 imports / 36 target closure |
| ProfileFactoredTransitionDescriptors | 14,702 B; SHA-256 `6bf19191fecdf04657a5a30b76057d39c51588e3d54c9be43d2dcc912dd777e6`; commit `18c965c8e8c2591bcc5d52a93247c5e11ad4f366` | Root `b1eae0d254bff66784f0d4774fa75962e27c7ecc`; original 552 comparisons adopted without replay | 87 accepted + Factored pending = 88 imports / 89 target closure |

These counts follow the repository's P196 module inventory. The descriptor
module also imports `Init.Data.List.Perm`.

The new work compared 119 existing dependency rows and 22 consumed API texts;
all 141 comparisons passed. ClauseSemantics changes only its source/object
path aliases, with identical bytes and hashes. Exact public statements,
current dependency rows and the consumed API text are included beside this
report. Neither pending target has a supplied accepted object.

## CanonicalCacheKey's direct role

The source proves that the raw `List Nat × Option Nat` key determines one
existing Request. Its decoder retains the original left-to-right pair order,
reverses it once for Request's internal representation, maps None to slot 0,
and maps ordinary center c to slot c+1.

The physical acceptance lookup retains that ordinary center. Semantic Word
interpretation doubles the center exactly once through the existing
`request_native_word` bridge. The cache-call theorem retains the same cache,
receipt integer and final pool and derives the returned-ID and delta equality.

This is the required representation bridge. It has no label argument and
does not derive `AcceptanceAgreement`. The repaired CacheTrace proof bodies
preserve every consumed definition and theorem type. CacheTrace FULL remains
a separate execution gate.

## TransitionDescriptors' direct role

The source fixes the ordered 248 output applications and 62 target/input
applications, enumerates every state coordinate and proves their membership
characterization. Its source formulas are 248*N^3 output clauses, 62*N^3 input
clauses, 310*N^3 selected clauses and 930*N^3 literal occurrences.

Its last theorem removes arbitrary row-validity for those two families.
It still requires one unchanged Quotient.Rows witness M, rc, z, last and
InterpretsClause for every selected row under the same numeric assignment.

These lists are family projections. In the pinned Python adapter, route
clauses occur inside the input loop before that state pair's input clauses.
Their output/input concatenation is not the complete builder CNF. Initial,
source collection, route, short/long, final-output and other families remain
separate.

The latest retained Factored repair preserves the consumed definitions and
public theorem type. Root reports a failed current original; its later update
isolates one 126:6 mismatch and says a single-normalization repair is underway.
No successful object or FULL acceptance is supplied by this audit.

## The actual missing label implication

The accepted capture checker constrains exact keys, positive returned IDs,
one supplied final pool, and exact signed literal order and multiplicity.
Its checkCapture definition takes no label, DFA, Rc or x.

The accepted PoolTransport theorem moves from a projected pool to the
caller's full pool on observed keys, but explicitly retains
`AcceptanceAgreement q label`. This premise cannot follow from those checks
alone. For N=1, let label be constantly `Atom.s [] 0`. Its terminal equation
would require `Atom.s [] 0 = Atom.e 0 slot`, impossible by constructor
disjointness. That change of label affects none of the capture, ID or cache
checks, because they do not mention it. An empty old CNF provides no further
restriction. This is a logical scope argument, not an executed counterexample.

A cached acceptance call has an empty tape, so observed-key pool agreement is
vacuous. Cached prefix ancestors can also suppress getters. A useful finite
label certificate must therefore cover all required prefix, transition,
terminal and acceptance keys, including cached keys absent from this tape.

## Retaining the original assignment

ProfileOriginalPoolAssignment already supplies original-clause and compact-cut
conclusions using

`truthAssignment (NativeCNF.Meaning M (liftRc quotientRc) x) ∘ label`.

A continuation must retain the same M, x and label and pass
`rcNative := liftRc quotientRc`. Substituting the quotient relation directly
or choosing another label would silently change the assignment.

Its PoolLabelAgreement covers the existing Rc/d projection only. That typed
physical-key domain differs from the prefix/acceptance d/s/e/accept domain.
A common authenticated raw snapshot and the exact shared d projection must
be bound; s/e/accept label equations are additional obligations.

For Factored, Rc/d interpretation is insufficient. Its finite clauses use
group/z/route/last aliases. The original seven-family NativeCNF.Atom has no
SuGroup, SuZ, SuY or FcFinal constructor. Their truths must be established for
the same supplied assignment; a fresh interpretation is not automatically
compatible with the old numeric values.

The incoming-profile Python adapter calls `learner.ids.id(key)` directly.
Those factored lookups are outside the Learner.v-only prefix/acceptance capture
scope. A successful method capture would not certify that separate builder.

## The next direct finite obligation

A computable checker may validate a complete finite typed-key/ID certificate
against the same supplied pool and label, then prove the existing
AcceptanceAgreement predicate. Such a checker must enumerate every required
key, check the exact pool ID and fixed-label value, preserve duplicate
occurrences, and reject missing/extra/ill-matched rows. It must not allocate
IDs, choose another label, or accept the agreement proposition itself as an
unverified hypothesis.

Root has assigned that as the next separate source-only task after this
reconciliation. No implementation or soundness theorem is claimed in this
packet. Actual pool/capture authenticity and old-CNF satisfaction remain
separate even if that checker is later proved.

Collector InterpretsClause remains a distinct task, pending actual Factored
acceptance and actual family/alias correspondence.

The authentic caller remains source-only: M01 is retained, M02-M09 and all 40
actual fields are unbound, and no compatible runtime release exists.
Hard-wall, hard-RSS, reentrancy/hook, ledger non-deletion and descendant
containment gaps remain open. No actual trace or label certificate is supplied.

## Evidence

- `findings.json`: current scope and remaining obligations.
- `canonical_current_dependency_assessment.json`: exact 34+1 inventory.
- `descriptors_current_dependency_assessment.json`: exact 87+1 inventory.
- `exact_endpoint_statements.json`: all seven existing public statements.
- `new_binding_comparisons.json`: 141 new comparisons and exact API text.
- `METHOD.md`: inspection and publication boundaries.
- `reference/`: unchanged raw source and previous review aliases.
- `history/retrieval_path_corrections.json`: two wrong-path 404s and
  manifest-derived corrections, without fabricated missing bodies.

No original log/archive, decoder, compiler, solver, Lean checker, subject
parser, fixture, old validator, runtime probe, ref or main mutation occurred.
