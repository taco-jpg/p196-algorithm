# Exact rec0 insertion and a single-reference all-time criterion

Label: LEAN-VERIFIED.

This package closes the missing Lean connection between the published rec0
insertion rule and ordinary decimal reverse-and-add. The input arithmetic,
every carry, the returned raw word and every intermediate nonpalindrome are
part of the theorem statements or their proofs. The returning-centre
existence premise remains unproved.

## Attribution and novelty

The all-centre insertion mathematics comes from
[AgentN10UniversalPumpLemma](../../bands/guarded-shells/universal-pump-lemma.md).
[Agent1P8Ref80Lift](../../certificates/finite-core/p8-reference-width-conditional-all-time-lift.md) supplies the earlier paper criterion
using a sharper two-inlet shield. The period240 paper threshold appears in
`calculation/decimal_frontier/period-eight-centres/fixed-centre-period-sat-census/FINAL.md`, Section1.
These results are credited as prior mathematics. The new contribution is
the complete kernel-checked normalization/pairing argument and its ordinary
all-time consequence using the conservative reserve q0>=T.

The literal eight phase caps of length39 and tiles of length20 are imported
from `N76AssemblyMod11.Data`, where they already exist. No duplicate table
is introduced. Existing `LatticeBand` normalization and `MovingWall` pairing
lemmas provide the general list arithmetic.

## Exact ordinary one-step statement

Write B_t for the cap, W_t for the tile, and

\[
P(t,q,C)=B_t W_t^q C\operatorname{rev}(W_t)^q\operatorname{rev}(B_t).
\]

The operation on coefficient words is exactly

\[
\mathcal T(P)=\operatorname{pairs}(\operatorname{digits}_{10}
  (\operatorname{val}_{10}(P))).
\]

Its numeric value is the ordinary reverse-and-add successor of val10(P).
The coefficients of C need only lie in0..18. No symmetry, centre-length,
midpoint-parity or presumed physical carry recurrence is an input hypothesis.
The seed used in the numeric theorem is val10(P), whose digits are derived
by canonical normalization.

For every r>=0, `actual_pair_step` proves

\[
\mathcal T(P(t,r+1,C))=P(t+1,r,F_t(C)).
\]

The function F_t computes the exact normalized central digits, including
their actual outgoing carry, then pairs them. It is independent of r.
Thus the same returned-centre calculation applies at every exterior width.
The transformed centre is symmetric and still bounded by18.

An absorbing copy of the high-side tile removes dependence on the centre's
outgoing carry before the repeated high blocks. If an overflow digit is
added, the first high-cap digit moves into the centre and the high tile is
rotated. Two finite list identities establish this move for each phase;
the marker transport lemma establishes it for every repetition count.
No finite list of sampled centres is used to infer centre generality.

The paired normalized source has the next cap as a literal prefix. Every
such cap contains an odd coefficient. A palindromic digit word would give
only even pair sums, so `template_safe` proves that val10(P(t,r+1,C)) is
nonpalindromic. This uses the successor pairword, avoiding the invalid
inference that an odd coefficient of an unnormalized input already proves
its normalized value nonpalindromic.

## One reference return gives all widths and all time

Suppose T>0, 8 divides T, q0>=T, e is a natural number, and the following
complete equality of raw coefficient lists is proved for one finite C:

\[
\mathcal T^T(P(t,q_0,C))=P(t,q_0+e,C).
\]

Iterating the exact one-step decomposition consumes T exterior tiles.
Cancellation of the identical raw prefix and suffix determines the full
transformed centre:

\[
F^{[T]}_t(C)=W_t^{T+e}C\operatorname{rev}(W_t)^{T+e}.
\]

This establishes the same complete return at every q>=T, including every
q>=q0. Cancellation takes place on lists; coefficient evaluation is never
treated as injective. The registered `reference_return_all_widths` endpoint
states the larger-reference-width form.

After k return blocks the exterior count is q0+k e. For a remainder
0<=r<T, the count q0+k e-r is positive. The one-step safety theorem applies
at every such ordinary time. `orbit_wordIter` identifies the coefficient
iteration's value with the original numeric orbit. The final endpoint
therefore produces a positive seed with all iterates nonpalindromic,
conditional only on the stated bounded-centre and raw-return premises.

`t240_return_suffices` specializes the criterion to t=0, T=240, q0=240,
e=3. It still requires the exact equality from q240 to q243. No particular
C satisfying it is present in this package.

The conservative q0>=T threshold in this package does not itself formalize
the older paper's q0=5 threshold for T80 or q0=11 for T240.

**Current coverage update (2026-12-23).** [P8SharpShield](sharp-160-step-shield.md)
subsequently formalized the q8/time160 shield, and
[P8SharpShield240](rec0-240-step-sharp-protection.md) proves `RawShield 11 240` and exact
q11-to-q14 versus q240-to-q243 return equivalence. The q5/time80 paper threshold
remains a distinct obligation in the reviewed registry.
[P8SharpShield240.Trace80](../../../lean/P196/P8SharpShield240/Trace80.lean) is the final
80-edge suffix of the time240 construction. None of these conditional return
theorems supplies a returning centre. The present proof is sufficient for a
candidate whose local junction equations establish the return at all widths.

## Verification and scope

Five Lean4.19.0 modules expose21 registered endpoints. The official
changed-files verifier passed against commit7f404a15d8aca252db56b4bc6b7b2e763bea10c1,
with all five modules independently replayed by lean4checker and all21
registered endpoints axiom-audited. Independent semantic review also passed.
Only the permitted standard axioms occur. The finite phase identities use
kernel reduction.

The distinct T240 moving-junction search is separate from this theorem.
Solver timeouts, implementation controls and private parameter ledgers are
not proofs of an accepted centre or of nonexistence. This formalization
supplies a missing all-time validation lemma; decimal existence and 196 remain
unresolved.
