# SAME-history shifted-phase exclusion 和 variable-depth exit transport

Status: SOURCE_ONLY_UNCOMPILED. No host, native, provider, seed/table, branch or ref action belongs to this packet.

## Exact change

The old packet 0c6daf59ef69ee2c53ff49309557eedcc5b1335e remains immutable. Its u5=2 result gives two true column6 phases, with distinct reflected inlets:
- u6=7, v6=14, q6=8, beta_v7=0.
- u6=9, v6=18, q6=17, beta_v7=1.

The new source removes the first of these phases using the SAME a->r->u->v history. The second phase remains. No full q3=10 or q4=17 exclusion is claimed.

## Reusable arbitrary-cut obstruction

The raw theorem source_thirteen_cannot_enter_low_v is stated at an arbitrary valid i, with i+1<L. Its full physical history has W=L+1, an admissible growing a->r map, 和 the complete three nongrowing r->u->v->q maps. Every reflected quantity is an actual carry of its own full row.

At j=i+1, the growing equation from a_i=13, c_a(j)=1 和 beta_a(i)=1 is
r_j + 10*c_a(j+1) = a_j + 4 + beta_a(j).
The true forward recurrence gives c_a(j+1)=(a_j+1)/10. The admissible bound a_j<=18 gives r_j>=3 in all three symbolic regions a_j<=8, a_j=9, a_j>=10.

The retained beta_r(j)=0 forces r_j<=9. With c_r(j)=0 the next carry is0, so the nongrowing r->u map gives u_j=2*r_j+beta_r(j+1)>=6. The retained beta_u(j)=0 gives u_j<=9; c_u(j)=0 then makes its next carry0. The actual u->v map gives v_j=2*u_j+beta_u(j+1)>=12. The retained beta_v(j)=0 independently gives v_j<=9. This is the contradiction. No independent carry inlet is introduced.

The second raw theorem two_ten_successor_high supplies this obstruction from either of the two old successor phases. The source data at the arbitrary current cut are a_(i-1)=9, c_a(i)=0, beta_a(i)=1, c_r(i)=1, beta_r(i)=0. The previous reflected a recurrence yields beta_a(i-1)=1. The a->r equation becomes
r_i + 10*c_a(i+1) = a_i.
The r->u equation and the true reflected r recurrence give:
- u_i=7: r_i=3, c_r(i+1)=beta_r(i+1)=0, hence a_i=13 and c_a(i+1)=1. The first theorem excludes this phase.
- u_i=9: either a_i=14, c_a(i+1)=1, r_i=4, c_r(i+1)=beta_r(i+1)=0; or a_i=9, c_a(i+1)=0, beta_a(i+1)=1, r_i=9, c_r(i+1)=1, beta_r(i+1)=0.

The complete old TwoTenSuccessorAt remains in TenHighPhaseAt. In particular the surviving phase retains u_i=9, v_i=18, q_i=17, the low/reflected u cuts0/0, low v carry1, reflected v inlet1, 和 the q cuts1/1. These changed inlets are not identified with the older TwoTenAt state.

## Supply from the unchanged original nine inputs

retain_same_ten_shifted_phase has the identical nine binders of retain_same_ten_continuation. It calls that parent exactly once. Its returned w/W and every v/u/r/a witness are the same destructured objects; all old conclusions form the first conjunct.

In the q4=17/u5=2 arm, the old correlated row gives r5=11 和 beta_r6=0. The old GrowingTenJoin b=1 split has:
- a5=18 with r5=10, which is inconsistent here;
- a5=9, c_a6=0, beta_a5=beta_a6, r5=10+beta_a5.
The latter gives beta_a5=beta_a6=1. EarlierTenPorts gives c_r6=1. The old transport supplies the two phases at6.

The necessary room for the genuine next column is derived internally. The parent has 7<=L and P=L+2. If L=7 then P=9, so the retained g-nine state at4 lies exactly at the odd center, contradicting the existing nine_state_not_at_center theorem. Therefore 7<L. No new width or age premise appears in the original caller.

## Variable-depth transport on the surviving history

IntervalSum f s n is the sum of exactly n successive coefficients beginning at s. interval_sum_append supplies literal concatenation:
IntervalSum f s (m+n)=IntervalSum f s m+IntervalSum f (s+m) n.

The existing source596184 supplies each actual column identity
g_i+10*O_i=32*(r_i+r_(i-1))+I_i,
where I_i and O_i are its exact AncestralIn/AncestralOut functions of the SAME r/u/v/q/h/p carries, with the original <=126 bounds. The new source reuses that theorem; it does not replace the functions with freely chosen bounded numbers.

Induction gives, for every s>0 and s+n<W:
sum_(j=0..n) g_(s+j)+10*sum_(j=0..n) O_(s+j)
=32*(r_(s-1)+r_(s+n)+2*sum_(j=0..n-1)r_(s+j))
 +sum_(j=0..n) I_(s+j).

AncestralIntervalBalance also retains the complete existing AncestralColumnBalance at every cell, including both upstream balances, all incoming balances and true carry bounds. The identity composes for arbitrary length; it is not another fixed-radius coordinate list.

The Actual theorem applies this to the already supplied first-exit offset k and returnIndex. It preserves FirstGReturn and the exact old RetainedPostReturn at those same indices, including r=W and r+1=W. It never invokes a new least-return constructor.

The supplied before-band cannot cross either true center. The old nine-state center theorem gives 3+k<=(P-1)/2. In the u5=2 arm the parent already gives k>=4. Set s=6,n=k-3; the old r5=11 then yields
9*(k-3)+g_(3+k)+10*IntervalSum O 6 (k-2)
=32*(11+r_(3+k)+2*IntervalSum r 6 (k-3))
 +IntervalSum I 6 (k-2).

The complete SourceGuard remains inside the unchanged SameGrowingCoupledContext. A nine following a later return is still conditional in the retained PostReturn result. Neither every return followed by nine nor exclusion of an even center outside the existing nine band is asserted.

## Remaining mathematical obstruction

The source does not show that the surviving q6=17 phase repeats. Its two a6/r6 alternatives have different low carries. Future cells must satisfy the exact interval identity and their individual full ancestral balances, but no sign, parity, or monotone quantity has been proved that makes those equations contradictory at the supplied exit/return. Thus an arbitrary-depth exclusion still needs a further correlation of the actual AncestralIn/Out functions, or a separate actual-history restriction. Replacing them by independent numbers in0..126 would lose precisely the needed information.

The q4=8 branch and all q4=17/u5=1 alternatives remain unchanged. The new excluded arm is only q4=17,u5=2,q6=8; its q6=17 sibling remains.

## Custody 和 source inspection

The first published raw draft26a8a35470762078aff2203c68334557090b703d is retained. A source inspection found that the uniform constant-sum proof should explicitly use Nat.mul_succ for variable value and n. The selected892101169ac0a60a2ebb6ba8d13060a0bf1bb380 changes only that proof span. All raw headers, definitions, imports, options and audits are unchanged. No compiler failure is alleged.

The full audit has153 complete declarations,1045 explicit source arguments,87 full definition-body assertions. The recursive IntervalSum assertion retains both defining cases and uses function extensionality plus the two Nat constructors. No axiom output is claimed before execution.
