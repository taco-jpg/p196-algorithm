# Width19 First228 search with only phase41 prefix 10,6,6

**Status: inert source and runtime preparation. This exact predicate has not been built or queried.**

Case: d64b-first228-width19-phase41-1066-relaxed-search01.
Proposed branch: research/d64b-first228-width19-phase41-1066-relaxed-search01.
Proposed sole parent: 4b1a3968c33c1f23debc304ebdcb2b7155caddc8, tree 47c2df886084f87614a3acec40ef3d3c8956af90.
Root owns independent runtime review, exact candidate binding, and one activation.

## Predicate and scope

Call the unchanged original encoder once as `build(19, 228, closure=True, t0=0)`.
Append exactly three unit clauses fixing `Q[193][:3] = [10, 6, 6]`.
No auxiliary variables, leading selectors, terminal selectors, carry traces,
tail constraints, mass filter, or lap equalities are added.

The original 228 edges include the actual 227-to-0 closing edge. There are
229 width19 rows, coefficients in 0..18, and explicit Q228=Q0. The three lap
words Q0, Q76, and Q152 remain independent; no equality or inequality between
them is imposed. Other cells and corresponding lap slots remain restricted
only by the original encoder.

SearchGoal.lean.txt records an uncompiled objective. It asserts no existence,
nonexistence, or reachability from 196.

## Retained history and novelty

The first consumed query, d64b-first228-width19-phase41-survivors-search01,
allowed Q193 prefixes 10,6,6 and 14,11,11 with four leading selectors,
three terminal selectors and sixteen physical carry traces. Its observed
UNSAT is bound to outcome8cf93bd25c2911fd429b91c5cbf0e601ce0c2bf6 and
retention1418daca5c066519d35b1a9442476e244ce7f83c. This new predicate
removes every auxiliary restriction from its 10,6,6 branch. It is not
disjoint from that earlier branch, and it is not a superset of the entire
two-family disjunction. No semantic inequivalence or change in satisfiability
is claimed.

The separately consumed prefix-only 14,16,1 query ran once at candidate
4b1a3968c33c1f23debc304ebdcb2b7155caddc8, run52124902898. Its complete saved envelope
a4018722ab36736d6027985652488a2cea42b2cd records 178429 variables,
2081415 clauses, UNSAT in 39.449235250000015 worker seconds, and 703380 KiB
maximum RSS. Those observed results remain scoped to that exact predicate;
they are not Lean exclusions. The new prefix is disjoint from 14,16,1.
This preparation reads the saved immutable envelope, not an original log,
artifact, or solver.

Dedup retains no identical consumed receipt or competing owner for the
exact original build plus only the 10,6,6 prefix units. This is a bounded
retained-history statement, not an exhaustive claim about unpublished
attempts. The original unfinished width18 history remains UNKNOWN.
No old query, 15120-case validation, candidate check, or proof is repeated.

## Exact reusable construction

The original encoder fda3296e3677657751dd27c54a56735cff4bb186, reference
f9c5e439d719c3e6ceda9d02408b1b78d8eb494b, and fixture
c887783d9b123447551d98269b24513e74f18bb8 remain unchanged.
The builder differs from the executed third-family template only in its
case and prefix literals. Candidate checking keeps all 228 original direct
edge checks, all 228 reduced-reference checks, every coefficient bound,
and explicit Q228=Q0. Only its prefix and input-identity bindings change.

A positive model produces a candidate ordinary seed using a=k=2. The
certificate emitter keeps the same construction: literal data, 19 groups
of 12 original edge obligations, and final assembly, totaling 21 uncompiled
Lean modules. Only case, namespace and completion labels change. Each
original edge must be kernel checked through
`MovingWall.mwedgeOK 10 (N228Construction.edge228 Q t)` before acceptance.
The final source also checks the literal seed value and uses the existing
First228-to-Lychrel theorem. Python success alone is not a witness proof.
A certified result would concern some ordinary decimal seeds, not reachability
from 196.

A bare UNSAT return is an observation about this fixed encoded family.
No Lean exclusion, general width19 impossibility, or checked UNSAT certificate
is claimed.

## Bounded future invocation and preservation

The worker and requirements are byte-identical to both completed runs:
Python3.12, python-sat1.9.dev27, Cadical153. The launcher changes only its
case literal. The workflow changes only case, display and artifact labels.

One worker may build once, create one solver, and solve once. The complete
worker budget is 8GiB address space, 1200 CPU seconds, 1200 wall seconds,
and one thread, including build, solve, candidate checking and uncompiled
certificate emission. Workflow limits remain 5 minutes for installation,
23 minutes for the worker step and 35 minutes for the job. There is no
automatic retry, fallback, width sweep, or compiler invocation.

Every outcome retains complete stdout/stderr, exact input snapshots,
invocation and solve intents, raw result and any candidate/certificate
files. The existing bounded log envelope uses exact UTF8/Git/SHA256 pins
and numbered 12000-character base64 chunks. Complete CNF/model bytes remain
in the artifact, pinned in the envelope; oversized envelopes are explicitly
artifact-only. No credentials or environment dump is printed. UNKNOWN,
wall timeout, signal, missing output and UNSAT stay distinct.

Root must bind independent source and runtime peers, the manifest, candidate
ancestry and a unique durable intent before the one branch create.
Preparation authorizes no execution or original evidence retrieval.
