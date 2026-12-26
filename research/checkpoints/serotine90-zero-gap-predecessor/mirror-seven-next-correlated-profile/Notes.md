# Mirror7: correlated next physical cell

Status: SOURCE_ONLY_NATIVE_PENDING. New scope: two modules, two complete endpoints, full24/full13 (37 explicit inputs), two complete imported examples,25 project-source nodes. The generic result retains the complete forward profile and reuses the reviewed next-non-nine theorem. The actual result retains all80 parent constructor components and appends component81 on the SAME rows.

## Exact branch meaning

At the supplied mirror index i, write
gamma = carry v (V-(i+1)),
eta = carry q (W-(i+2)),
theta = carry p (W-(i+2)),
epsilon = carry d (W-(i+2)).
These are actual carry applications, each bounded by1. The next low q/p/d cuts are0/1/1.

The first branch is
(v,q,p,d,r) at i+1 = (0,7,16,14,9),
with gamma0 and eta=theta=epsilon1.

The second branch has q(i+1)=8,
p(i+1)=17+eta,
d(i+1)=15+2*eta+theta,
r(i+1)=10+4*eta+2*theta+epsilon,
and exactly the correlated alternatives
(v(i+1)=1,gamma0) or (v(i+1)=10,gamma1).
No reflected bit is replaced with an unrelated witness or fixed without a proof.

## Symbolic derivation

The forward-seven profile supplies d low0/high1 and r high1 at i+1, in addition to the q/p cuts0/1 and low q1. The inherited p equation gives low p1. The actual growing delay from v_i7 is7+gamma, giving Q>=7. The actual q reflected recurrence with high0 gives Q<=9.

The d reflected recurrence gives D>=9. The imported mirror7 theorem excludes D9, hence D>=10; admissibility gives D<=18, so the next low d carry is1. The actual d-to-r emission is R+20=2D+epsilon. The r reflected recurrence gives R>=9, hence D>=14.

If Q9, the q low recurrence gives next low1 and P in[9,10]. The p low recurrence gives next low1, and the p-to-d emission forces D<=2, contradicting D>=14. Consequently Q is7 or8 and the next low q carry is0; P>=15 then fixes next low p carry1.

For Q7 the equations are P=15+eta and D=11+2eta+theta. D>=14 and the actual bit bounds force eta=theta1, P16 and D14. R>=9 then forces epsilon1 and R9. The growing emission and the actual v reflected recurrence force gamma0 and v(i+1)=0.

For Q8, direct substitution yields the displayed P/D/R formulas. The growing emission is8=v(i+1)%10+7+gamma. Together with gamma=floor((v(i+1)+later_reflected_v_carry)/10), the actual later carry bound and v(i+1)<=18, gamma0 gives v(i+1)=1 and gamma1 gives v(i+1)=10.

These are symbolic interval and equation arguments. No source coefficient, carry-tuple, row, or orbit enumeration was performed.

## Boundary and actual transport

The source uses only the inherited room i+1<V. No premise i+2<V is added. The reflected v cut V-(i+2) is bounded using Nat.sub_le, and v is read only at i+1. In particular the proof does not discard the possible terminal-cut equality i+2=V from the vNext10 arm.

The actual full13 caller is unchanged from e949074bf0695e95b6683608d690fe76c57c7708. Its entire public result and80-component constructor prefix remain literal. The new universal conditional uses the same p/q/v/d/r, V/W and selected-profile index. No caller age or fresh representative is introduced.

The908-character canonical transport block is copied literally from2a800f2dfb4351ba1818896e875a3693774a6ab4. It derives admissibility of d/r, derives dNG from the actual target outer5, obtains the canonical output at orbit196(k+1), and uses value_injective at that SAME value and width to identify supplied r. It then derives the complete d-to-r column join. No private imported theorem is called.

## Provenance and limits

Root proposed the next-cell formulas. /root/strip_states_review authored both complete Lean sources, metadata and source checks. /root/zero_gap_review supplied a bounded symbolic-algebra sanity check before the source handoff; that message is not a full independent source review.

The held23-source closure was inspected for an exact existing supplier; only the prior mirror7 next-non-nine theorem supplied this specific obstruction. This is a bounded cached-source check, not a repository-wide absence claim.

The parent mirror7 independent155 index is1b6a942e6f35de5f65935f36f63173c2d8325b9f. Parent source authority remains source-only/native-pending. No new Lean/native acceptance, occurrence, unconditional recurrence, original196 entry, or host-readiness claim is made. No provider, original artifact, runtime, ref or host action occurred.
