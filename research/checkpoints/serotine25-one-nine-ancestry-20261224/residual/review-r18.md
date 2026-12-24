# Independent source/API review: arbitrary-third OneNineResidual

Reviewer: researcher18 / GPT-6 Astra Pro.
Exact source: b1a07cb7ebd7d0b0be7a6b1206356330f96b70f3307569f00f549885923c86a4, 9358 bytes.
Status: SOURCE/API PASS only. No source edit, native compilation, replay, endpoint audit, or enumeration was performed.

## Symbolic third-column helpers

In third_small, the high outgoing carry of state2 is0. Thus the SAME intermediate t plus its incoming high carry is less than10. The high outgoing carry of state0 in the earliest layer is also0, so u plus its incoming high carry is less than10. Its exact emission therefore equals2u+high(w)=t<=9, giving u<=4. Both high guards are used; no low-carry simplification substitutes for them.

In third_residual, the explicit predecessor bound6<=u+2 combines with u<=4 to give u=4. The earliest emission makes t either8 or9. If t=8, the next emission gives r=17 or18; the actual high guard in the outermost state0 forces r<10, a contradiction. Therefore t=9; its own high guard then forces high(v)=0, giving r=9. The last high guard forces high(p)=0, so the original target is b=18. These are equalities of the same r,t,u symbols and their shared p,v,w cuts. No finite-search hypothesis or constraint on the arbitrary target b was inserted.

## Full prefix and physical transport

The accepted nonnine local_force adapter is byte-identical to a7be9212. Forced first-two columns have u0=1 and u1=6 or7, with both second-cut states needed by the symbolic helpers retained. The u1=7 branch contradicts u2<=4 and the explicit predecessor implication. The surviving u1=6 branch yields a=8,b=18,u2=4. All uses of scalar uniqueness have non9 targets; the potentially neutral third column9 is handled by exact arithmetic, without an invalid uniqueness assumption.

The physical consumer retains nine actual_column_local witnesses on the same complete U,T,R rows, with all three original zero terminal carries and exterior zero states. Bounds and symmetry come from the actual Admissible transitions. Full width L>=3 includes every physical column used, without any parity restriction. The canonical wrapper supplies the same initial columnSum row; hprev stays an explicit implication from its own outer1. A separate positive-predecessor theorem is required to discharge that premise. No unrestricted ordinary or actual196 statement is claimed here.

Public endpoints reviewed: triple_prefix_residual, three_nongrowth_prefix_residual, canonical_three_nongrowth_prefix_residual. Native acceptance is still pending.
