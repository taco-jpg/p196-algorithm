# Parameterized SAME-row first-four phase classification

Status: source-only. No Lean/compiler/native execution has been performed.

The only direct import is the frozen UniformNineRun source. Write j=i+1. The theorem keeps the supplied A/E/U rows, their admissibility and widths E=A+1, L=E+1, both actual incoming growths, all three outgoing non-growths, and the entire NineRunState.

## E coefficient at the supplied exit

The existing step already provides the complete outgoing profile. The actual E-growth equation gives U_j=output(E,j), because E_i=9, E-low_j=0 and E-back_i=E-back_j=1. The A-growth equation gives E_j≤15; the actual E-backward quotient with next bit≤1 gives E_j≥9. Therefore U_j=4 and the column equation force E_j=14 and E-low_(j+1)=1.

## Three correlated A families

Let b=carry a j, c=carry a(A-j), p=carry a(j+1), d=carry a(A-(j+1)). These are the supplied function's actual carries. The inherited state and two column equations give

A_j+k+c = 14+10p,
c=(A_j+d)/10,
p=(A_j+b)/10.

For k=4, p=0 follows from A_j≤18 and c≤1. Then A_j+c=10. The backward quotient excludes c=0, so A_j=9,c=1,d=1. The low quotient forces b=0, and the retained previous-state equation gives A_i=4.

For k=5, p is a bit. At p=0, A_j+c=9; the backward quotient excludes c=1, leaving A_j=9,c=0,d=0,b=0 and A_i=5. At p=1, A_j+c=19 forces A_j=18,c=1. This third family retains A_i=5+9b and the actual binary b,d without further elimination.

Both A_j=9 families have p=0. The original growth carry a A=1 excludes j+1=A, so j+1<A is derived. The A_j=18 family has p=1; no extra room is attached to it.

## Original exit and finite run

The point endpoint retains the complete supplied NineRunState and OutgoingNineProfile before the additional phase predicate. The finite endpoint first returns the literal existing finite run-or-first-four disjunction. Its added implication refines every supplied j<n with that same phase/state and U-four equality; it does not select a new exit or repeat the induction.

No post-four nine-run closure follows: E_j is14 and U-low_(j+1) is0, whereas the prior NineRunState has E_j9 and that U low1. The GrowingNineUpperCutBoundary transport is deliberately absent while its original object custody is unresolved. No global row realization, extra age, or palindrome claim is made.
