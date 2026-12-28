# Actual [10,4,12,18] four-predecessor frontier

Status: SOURCE_ONLY_UNCOMPILED. This packet supplies Lean source and complete imported-type audit, with no Lean, kernel, parser, original, or native invocation.

## Exact history

The first incoming row must be nongrowing. Under a hypothetical growing input, the first columns force 9,14,7+9*a; the fourth emission is at most 17. Its nongrowing predecessor P has [5,2,6,9] and zero low and reflected carry vectors.

The accepted [5,2] growing exclusion gives the same-width second predecessor Q=[2,11,2,9+5*e], with e at most one, low [0,0,1,0,e] and reflected [0,1,0,1,1].

The accepted [2,11] small-third exclusion gives the same-width third predecessor R=[1,5,11,4+5*f+2*e], with f+e at most one. The already genuinely reviewed actual [1,5,11] fourth lower bound is applied to this exact canonical R. It removes only the fourth4 case, yielding f=1-e and R=[1,5,11,9-3*e].

The fourth predecessor S is growing in both surviving branches:
- e=0: S=[10,4+9*a,7+9*b,2+9*c], low [0,1,a,b,c], reflected [1,a,b,c,t]. All four bits remain. Length7 forces c=0 and t=b; length8 forces c=t.
- e=1: S=[10,4+9*a,16,9], low [0,1,a,1,1], reflected [1,a,1,0,0]. Both a values remain, and its length is at least9.

## Width and clock gates

Reflection at lengths4,5,6 and the odd middle9 at length7 force P's length, hence W, to be at least8. At W=8, R's same carry at index4 is both 1-e and e, impossible for a bit. Thus W is at least9 and S has length W-1 at least8. The e=1 branch has W at least10.

The accepted canonical numeric196 width bound is 2*L <= clock+7. Applied to this same S at k-4, it yields k at least13; the e=1 branch yields k at least15. Every intermediate clock, canonical witness, admissibility fact, width equation, and all-column join remains in the public statement.

## Dependencies and exact scope

Eighteen private utility declarations are byte-literal from accepted Task42, including the accepted binary-split two_eleven_growing_second_scalar. One scalar declaration is byte-literal from TenFourTenGrowingSelection. Its public actual lower bound is imported directly; this supplier has genuine source/API review but remains native-pending. No new native status is assigned to it.

Root supplied the preliminary row calculations and the saved seven-target diagnostic files. Those programs and enumerations were read, never rerun. Fresh checks here inspect source, declarations, exact public/audit types, caller arguments, provenance, and the published input bytes. They do not execute arithmetic cases or Lean.

## Residual obligations

Both S families remain open actual incoming frontiers. This packet neither asserts that these actual rows occur nor excludes them. The simple fifth-column bound does not close both branches. No global descent, cycle, or P196 conclusion is claimed.
