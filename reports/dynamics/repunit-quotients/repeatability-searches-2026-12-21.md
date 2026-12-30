# X07 renewal searches with explicit repeatability constraints

Date: 2026-12-21. **COMPUTED — bounded research checkpoint.**

**Decimal Lychrel certificate: none.** The checkpoint publishes the completed
attempts, including scoped solver failures and unresolved timeouts, to make
their exact coverage reusable. No decimal all-time theorem or general
nonexistence theorem is claimed.

## 1. Prior work used as inputs

The research started from live main
`9959500fc224934d808725feff52f5175b6bdf1d`, the latest 82 comments of issue #476,
and earlier local checkpoints. The existing
[three-addition return theorem](repunit-quotient-three-step-return.md),
[eleven-addition exponent-doubling family](repunit-quotient-eleven-step-exponent-doubling.md), and their
nonrestart results were treated as completed work. Earlier insertion searches,
the quotient-17039 walks, and the targeted four-pair predecessor queries were
excluded from the new scope.

The existing [MultiCounterJunction](../../boundaries/multiband/multi-counter-junction-format-and-obstructions.md) obstructions also
supersede older suggestions to search wider centres in the specified neutral
p11/p12 band architectures. Those results are restricted to their stated
band/orbit hypotheses; they do not exclude all decimal reverse-and-add orbits.

All new files are under
[`calculation/new_structures/dynamics/repunit-quotients/repeatability-search`](../../../calculation/new_structures/dynamics/repunit-quotients/repeatability-search/).
Historical local filenames in `checkpoint.json` are logical references, not
bundled copies of prior work.

## 2. Direct return synthesis

Write $S(n)=n+\operatorname{rev}_{10}(n)$ with ordinary unpadded reversal.
For a decimal word $x_m=A U^m B$ of width $h$, impose

$$
N_m=x_m\Vert\operatorname{nineComplement}(x_m)
   =(10^h-1)(x_m+1),\qquad x_m+1\equiv2\pmod9,
$$

then seek $S^T(N_m)=N_{m+1}$. Linked finite sizes share the literal blocks.
The constraints include correct intermediate digit lengths, decimal carries,
nonpalindromicity at every recorded state, and an initial growth step. A
two-band variant uses $x_m=A U_3^m B V_4^m C$.

The nine models returned four scoped UNSAT statuses and five timeout/UNKNOWN
statuses. Complete commands, dimensions and durations are in
[`research_synthesis/results.json`](../../../calculation/new_structures/dynamics/repunit-quotients/repeatability-search/research_synthesis/results.json).

| Collars $(|A|,|B|)$ | Block length | Additions | Linked sizes | Growth restriction | Solver outcome |
| --- | ---: | ---: | --- | --- | --- |
| (3,3) | 3 | 12 | 1,2 | $(10)^6$ | UNSAT |
| (5,5) | 7 | 28 | 1,2 | $(10)^{14}$ | UNSAT |
| (3,3) | 3 | 24 | 1,2 | Free | UNSAT |
| (4,4) | 4 | 16 | 1,2 | Free | UNSAT |

The other five attempts timed out, including the mature linked sizes 3,4 and
the one-phase two-band model. Each UNSAT status concerns the exact encoded
finite predicate. Larger collars, higher thresholds, other periods and other
templates remain outside that status. No independently checked UNSAT proof
artifact or Lean proof is supplied.

Both bit-vector engines passed the existing binary four-step family
$x_m=11\,0^m10$, a phase of [REPORT_202, Section 5](../../bands/complementary/arithmetic-conditions-paper.md).
Separate ordinary base-2 integer arithmetic checked every control transition.
The control is reused validation, not a new research result.

## 3. Ancestry filter used in new two-phase models

For the guarded scalar quotient, set $A=10^m-q$ and track five signed outer
differences $r_i=A_i-A_{m-1-i}$. The next complement satisfies

$$ A'=A-R_m(A)-1+9g10^m. $$

The finite transition graph permits both values of the unknown inward borrow.
It contains 2,345,778 source prefixes and 3,518,667 distinct edges. Repeatedly
removing a vertex with no remaining predecessor retains 497,471 prefixes.
The greatest recorded removal depth is 48. Thus a 49-step guarded history,
with every tracked quotient width at least 10, ends in the retained set.

The set is an overapproximation. Membership does not supply a physical
predecessor chain. A repeating bridge with shorter guarded intervals need not
obey this long-ancestry restriction. Recorded implementation validation used
50,000 ordinary-integer transitions and 1,000 depth-49 checks.

The filter then constrained genuinely new physical endpoint equations
$N_0(m)\to N_1(m)\to N_0(m+1)$, with two periodic blocks of lengths 3 and 5:

| Model | Legs | Additional restriction | Solver outcome |
| --- | --- | --- | --- |
| General retained-prefix family | 16+16 | Each mode admits a 49-edge prefix path; common free clocks | UNKNOWN, timeout |
| Saved entrance types in new endpoint equations | 16+16 | Eight previously saved prefixes retained by the new filter | UNSAT, scoped |
| Compatible p8 ports | 12+20 | Existing exterior phases 0 and 4; alternating growth; specified collars | UNSAT, scoped |

The last model uses existing outer coefficient ports $(17,5,0,2,1)$ and
$(17,8,17,13,2)$ to select compatible local transitions. The full interior
return still failed under the selected constraints. Exact ports, source
versions and commands are in
[`research_ancestry/results.json`](../../../calculation/new_structures/dynamics/repunit-quotients/repeatability-search/research_ancestry/results.json).

## 4. Two-counter relay

Using low-first digits, form

$$
A(a,b)=D\;u^{9(a+b)}\;E\;v^{9b}\;1,
\qquad N(a,b)=A(a,b)\,(9-A(a,b)),\qquad a,b\ge1000.
$$

The words $D,E$ range over 18 selected representatives of existing repair
records. Their composite gauge classes are not asserted to exhaust all
combinations of the original 136 records. The two gap alphabets are
$\{0,9\}$ and $\{3,6\}$, each giving 1,296 source descriptions.

The imported exact affine oracle followed at most 80 symbolic additions per
description, with a 400-run stopping bound. The detector compared complete
pairwords and sought a positive nondepleting integral counter translation or
counter swap. All 2,592 descriptions completed without an accepted cycle.
These are source descriptions, not a claim of 2,592 distinct pairwords.

For a swap $(a,b)\mapsto(b+d,a+e)$, integer $d,e$ with $d+e>0$ permit the
initial domain $a\ge M+\max(0,-e)$, $b\ge M+\max(0,-d)$. One loop stays
above $M$; two loops add $d+e$ to both counters. The detector requires two
independent coefficient rows, so rank-one collapses are outside its scope.

The executed detector allowed rational shifts before integrality was added.
Its zero-candidate outcome persists under the stricter acceptance rule. The
saved source was not rerun over the completed sweeps. Detailed provenance,
logs and dependency hashes are in
[`research_relay/results.json`](../../../calculation/new_structures/dynamics/repunit-quotients/repeatability-search/research_relay/results.json).

## 5. Scalar quotient cycle discovery

With $x=q-1$, the exact scalar map is
$x\mapsto10^{\operatorname{digits}(x)}+x-R(x)$.
The scan covered 111,100 seeds with $x\equiv1\pmod9$, $x<10^6$ and at least
three digits. It sought insertion of one extra copy of a primitive block
of length at most $\min(8,\operatorname{digits}(x))$, within 100 scalar steps,
with additional linked checks at repeat counts 2,3,7. No candidate was found.
The scan stops when the width increment exceeds eight. It does not cover
nonprimitive inserted blocks, arbitrary multi-block templates or longer cycles.

The C++ scalar step was separately compared with the integer formula on
10,005 deterministic inputs. The saved reference checker reconstructs that
already-executed one-off validation. Commands and exact scope appear in
[`research_quotient/results.json`](../../../calculation/new_structures/dynamics/repunit-quotients/repeatability-search/research_quotient/results.json).

## 6. Provenance, verification and remaining condition

The complete synthesis total is **12 models: 6 scoped solver-UNSAT statuses
and 6 timeout/UNKNOWN statuses; zero decimal SAT candidates**. Timeouts provide
no exclusion. Finite linked-size satisfiability would still require an
all-parameter carry proof before it could certify an infinite orbit.

The synthesis source hashes identify the saved checkpoint versions after
base-2 control support was added; the base-10 constraints are unchanged.
Earlier ancestry source versions were reconstructed by reversing later
option-only edits; the final version is byte-identical to the executed final
model. Publication adds portable paths, compressed-data loading, scope
corrections and the reconstructed scalar checker. The published manifest
records the resulting source hashes. No completed research scan was rerun
for publication.

The unresolved condition is an actual full decimal return with an invariant
parameter domain, positive growth and nonpalindromicity at every phase.
No file in the checkpoint establishes that condition. No Lean module is added.

Publication validation: repository changed-file checks ended with `ALL CHECKS PASSED`.
The rules scan covered 5,281 Lean files and 310 projects; zero Lean modules
changed. Source syntax, JSON, compressed-data identity and portable dependency
loading passed. [Validation details](../../../calculation/new_structures/dynamics/repunit-quotients/repeatability-search/validation.json)
state the exact comparison base and scope. No Lean verification of the search
conclusions is implied.

## Concurrent checkpoint

[RenewalSynthesis20261221](../renewal/reproducible-model-synthesis-2026-12-21.md) landed during publication
at `5bf66a61eab26010b902bffa96a0a5029292e796`. Its literal-return batch uses
linked counts 3,4 with its stated collar combinations; the exact predicates
here are recorded separately. Its universal physical-prefix safe-set graph
is distinct from the scalar quotient-ancestry graph here. Both checkpoints
remain available; their counts must not be combined as a single exhaustive
census. The concurrent commit changes no imported dependency or Lean source.
