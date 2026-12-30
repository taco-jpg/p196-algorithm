# Complete guarded actual signed-cycle soundness

**LEAN-VERIFIED.** This package converts the full wider cyclic criterion in REPORT_218 section4. The source's local reframing identities were already registered in `Agent218CertificateAudit.TemplateReframe`. The all-time ordinary orbit theorem, including the explicit guards and initial realization, was a distinct paper theorem. `PaperSignedPadding` establishes canonical stripping and existential equivalence to the original checker; the present package proves soundness for the supplied guarded cycle, its original state representatives and every supplied ordinary realization.

## Exact finite input

A `GuardedCertificate` has a finite state list and a finite link list. Its period is the state count and must be positive. State and link lookup use the same default-value convention as the original checker. A link stores two independent four-coordinate padding vectors and two natural lower bounds. Short link lists cannot pass: a missing link has both bounds zero, contradicting the explicit lower bound of two. Extra links beyond the state count are unused, as in the original certificate format.

Write the left padding vector as p=(r,r1,r2,rk), the right vector as q=(j,j1,j2,k), the current bounds as ell,h, and the next bounds as ell',h'. `GuardedLocal` retains the original legal phase, bounded finite blocks and failure of the actual `StepPal` test. Its literal state equality is

\[
\operatorname{pad}_p(\operatorname{raw}(s))=\operatorname{pad}_q(s').
\]

`signed_link_iff` expands that equality into precisely the source's phase update and three common-padding block equalities (R). All eight exponents are independent natural numbers. The actual raw blocks and terminal carry come from the existing full normalizer; they are not arbitrary inputs.

The guard clauses are exactly (G):

\[
\begin{aligned}
&\ell,h\ge2,\\
&2+r+r_1\le\ell+\gamma,
\qquad2+r_2+r_k\le h+\gamma,\\
&\ell'+2+r+r_1\le\ell+\gamma+j+j_1,\\
&h'+2+r_2+r_k\le h+\gamma+j_2+k.
\end{aligned}
\]

`check_iff` proves that the finite Boolean checker accepts exactly these conditions at every cyclic edge, including the last-to-first edge. `checkWithInitial_iff` adds exactly the original `Agent109.Cert.Admissible0` predicate for the first state. The adapter `stateCertificate` preserves the state list and uses an empty original link list; original initial admissibility reads only the first state's center and exterior, so no bound or local condition is changed by this adapter.

## Actual guarded step

For any actual band lengths G>=ell and H>=h, define

\[
u=G-2+\gamma-r-r_1,\qquad
v=H-2+\gamma-r_2-r_k.
\]

These definitions use natural subtraction. `guarded_lengths` first proves G,H>=2 and the exact reconstruction identities

\[
G-2+\gamma=u+r+r_1,\qquad
H-2+\gamma=v+r_2+r_k.
\]

Thus neither remainder silently truncates a negative integer. The theorem also proves that the next lengths

\[
G'=u+j+j_1,\qquad H'=v+j_2+k
\]

satisfy the next state's original lower bounds. `guarded_affine_increments` proves the signed identities

\[
G'=G+\gamma-2+j+j_1-r-r_1,
\quad
H'=H+\gamma-2+j_2+k-r_2-r_k
\]

as integer equations.

`guarded_word_step` applies the already proved `stepWord_template_reframe` with these derived remainders. `guarded_actual_step` then uses the existing canonical integer bridge `pairWord_step`. Its conclusion is the exact next template of the actual ordinary integer, together with both preserved lower bounds. No state recurrence, carry schedule or numeric realization is assumed in place of this transition.

`guarded_successor_not_palindrome` applies the original `step_palindrome_template` theorem to the actual current integer. Its length-at-least-two requirements follow from the local guards, and its safety conclusion follows from the supplied failure of `StepPal`.

## Complete all-time criterion

`outerAt` and `innerAt` compute the natural lengths by iterating the derived local next-length functions. These are definitions used in the conclusion, not hypotheses about the ordinary orbit. `orbit_templates` proves by induction that, at every natural time t,

\[
\operatorname{pairWord}(\operatorname{orbit}(n,t))
=\mathcal T_{s_{t\bmod P}}
  (\operatorname{outerAt}(t),\operatorname{innerAt}(t)),
\]

and that both lengths satisfy the corresponding cyclic lower bounds. `orbit_signed_increments` proves the exact signed changes of these actual template lengths at every time.

`certificate_sound` quantifies every ordinary integer n realizing the first state at any allowed initial lengths. It proves

\[
\forall t\ge0,\quad
\neg\operatorname{Palindrome}(\operatorname{orbit}(\operatorname{step}(n),t)).
\]

The shift to the first successor is explicit, so the conclusion includes its time zero. This theorem requires no initial-admissibility premise when an ordinary realization is already supplied.

`initial_realized` uses the unchanged original `Admissible0` predicate and `template_realized` to construct an ordinary realization for every allowed pair G,H. `checked_realization` combines that exact realization with the all-time conclusion. `certificate_existence` gives the source's conditional existence theorem, and `wider_checker_sound` exposes the same theorem directly from acceptance of the full finite Boolean checker.

## Original checker inclusion

`ofOriginal` keeps the original state list and lower bounds, sets every left padding vector to zero, and copies every original trim into the right vector. `original_local` derives the added remainder guards from the original lower bound of two. `original_accepted` proves that every unchanged accepted original checker is accepted by the wider local checker. The period, all state representatives and the original initial-admissibility predicate are preserved exactly. This makes the relationship between the two concrete certificate formats explicit without asserting that a new accepting instance exists.

## Source coverage correction

The legacy audit previously grouped REPORT_218 sections3–5 under the already registered `Agent218CertificateAudit` scope. That grouping needs the following distinction:

| Source statement | Complete formal coverage |
| --- | --- |
| Section3: original lower-bound satisfiability criterion | Existing `CertificateBounds208.BoundSynthesis` and registered audit scope |
| Section4: local common-padding identity and strict local syntax example | Existing `Agent218CertificateAudit.TemplateReframe` |
| Section4: full guarded actual cyclic criterion | This package, especially `certificate_sound`, `checked_realization` and `wider_checker_sound` |
| Section5: period-three local six-phase erasure counterexample | Existing `Agent218CertificateAudit` counterexample |
| Section2: complete accepted-certificate saturated6/12 exclusion | Separate `PaperSaturated612` package |

The local identity and canonical-checker equivalence alone do not supply the full guarded orbit assertion. The source's finite1000-step regression observations and unresolved accepted-certificate search remain distinct from these mathematical theorems.

## Verification and scope

All five modules compile with Lean4.19.0 and Std. The21 registered endpoints use only the permitted logical axioms. The local kernel replay checks all five new modules, and the repository's official verifier supplies the publication gate. The package contains no unproved placeholders, custom axioms or external arithmetic oracle.

The result is a conditional soundness theorem for the source's fixed complementary-phase template and displayed padding relation, with arbitrary finite block widths and positive periods. It supplies no accepted instance or decimal Lychrel witness. It does not assert the false six-phase scalar-erasure generalization, or extend the format to phase9, reordered bands, vanished bands or arbitrary periodic bulk words.
