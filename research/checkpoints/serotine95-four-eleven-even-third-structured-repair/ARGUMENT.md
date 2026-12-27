# FourEleven scalar proof restructuring

The exact public theorem, all 13 caller inputs, all SAME-row outputs, every width cut, and the standalone imported audit are unchanged. Only the private proof of `growing_four_even_third` changes. This is an uncompiled repair candidate: the saved native result records a stack overflow without a declaration location, so no causal localization or successful repair is claimed.

## Explicit symbolic proof

Write `R = (x+u)%10`. The existing quotient hypotheses imply `R+10*l=x+u` and `10*v<=x+t<10*v+10`. The proof derives these equalities and bounds directly and constructs the required disjunction explicitly.

1. If `b=0,u=0`, the second remainder is `7+v`. The output equation is `5+2*c=R+7+v`. Nonnegativity and the existing bit bounds force `c=1,v=0,R=0`. The backward quotient bound gives `x<10`; reconstruction then forces `x=0,l=0`. This is the first left arm.
2. If `b=0,u=1,v=0`, the second remainder is `6`. The output equation forces `c=1,R=1`. The backward quotient bounds and reconstruction give `x=0,l=0`. This is the second left arm.
3. If `b=0,u=1,v=1`, the second remainder is `7`. Thus `c=1,R=0`. With `x<=18`, reconstruction `10*l=x+1` forces `l=1,x=9`. The backward lower bound then forces `t=1`. This is the third left arm.
4. If `b=1`, the unchanged premise `b<=u<=1` forces `u=1`. The second remainder is `8+v`, and the output gives `R+v=2+2*c`, hence `1<=R<=4`. Combining reconstruction with the backward quotient bounds and `t<=1` forces `l=v`; then `x=1+2*c+9*v`. This is the right arm for both values of `c` and both values of `t`.

The new proof uses four structural leaves, three local numeric simplifications, and explicit conjunction/disjunction constructors. It removes the 32-way product of five bit splits and the final global `simp_all`. No finite scalar enumeration, new orbit evaluation, or accepted proof execution was performed. All original hypotheses remain in the private type.

## Verification boundary

The 153 author checks authenticate complete saved input texts, exact inverse, all 17 headers, the other 16 whole declarations, the whole public proof/type, the audit, imports, options, caller order, failure partition, and zero execution counters. They are source/static checks, not a Lean acceptance certificate. Independent review and Root-owned native verification remain required. Recursion, heartbeat, runtime, restoration, and process limits are unchanged.

Primary tactic reference: https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/ . It describes iterative context simplification for `simp_all` and linear arithmetic with literal division/remainder for `omega`. This general documentation is not used to infer the unknown failing declaration or a successful native outcome.
