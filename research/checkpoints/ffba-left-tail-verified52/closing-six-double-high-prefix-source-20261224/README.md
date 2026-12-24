# Conditional actual closing-six prefix continuation

Status: source only; independent review, compilation and official replay remain pending.

The two true inlet hypotheses are phase-one prefix5 inlet1/exit1 and phase-two prefix5 inlet0/exit1. The existing next-prefix result then fixes the root seventh coefficient6.

Writing D=(prefix5(Q1)).dropLast, A=aligned(D,1,0), C=phaseTwoPrefix(A), and U=aligned(C,1,0), the new consumer retains the following same-row facts:

- prefix5(Q1)=D++[9], exitCarry(D,1)=1.
- prefix5(Q2)=A++[9], exitCarry(A,0)=1, last(A)<=17.
- Q3=C++[0,4,12,16,16], last(C)<=8, exitCarry(C,1)=0, exitCarry(C.reverse,0)=1.
- Q4=U++[0,9,5,14,14], exitCarry(U++[0],0)=0.
- Q5=V++[14,10,10], where V=ninePrefix(U++[0],1+exitCarry((U++[0]).reverse,0)), and exitCarry(V,1)=1.

Each raw identity keeps the complete physical source, target, selected pad and collar/border suffix. Actual bounds come from the next row's source guard. The final exit1 uses the accepted phase-six third-nine exclusion on the same Q; it does not assert a zero-prefix contradiction for the appended-nine map.
