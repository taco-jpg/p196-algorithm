# Cross-width merger exterior time separation (2027-01-01)

Status: exact integer finite-state verification completed independently; original Lean 4.19 kernel replay pending. This is not a Lychrel existence or nonexistence result. No claim about issue #962's AA/B construction or #653's weighted selector is made. Existing one-step collision classifications in P196.CrossWidthCollisionStates.Classification and P196.DecimalInverseFibers.WidthBoundaries.CrossWidth are reused.

## Definition and new global obstruction

F is ordinary reverse-and-add, with canonical decimal widths. C is the set of targets having positive predecessors of two different widths. For M in C of width >=6, F^t(M) is not in C for 1<=t<=11. For width >=12, if 1<=t<=16 and F^t(M) is in C, t=12 necessarily. Moreover M has high second digit 1 and low second digit 0, whereas F^12(M) has high second digit 1 and low second digit 1. Thus two successive C-to-C gaps <=16 are impossible once width >=12, even with varying clocks and arbitrary digit splitting. In particular a network of immediate cross-width mergers whose actual common futures advance at positive gaps bounded by 16 cannot be inductively closed at arbitrarily large widths. This does NOT exclude same-width mergers, unequal-clock joins without consecutive different-width immediate parents, larger gaps, or weighted rank constructions in general.

## Exact prefix necessity, all widths

Write p_i and q_i for symmetric pair-sum coefficients of the short and long predecessors (length d and d+1). Existing original arithmetic proves p_0=11, q_0=1, and short overflow/long flat. Both targets have outer digits 1,1. Let (x,y,u,v,h) be the port state at the next shell: short low incoming x and high outgoing y, long low incoming u and high outgoing v, and already determined high target digit h (the short high output is one column offset because its output grew). After shell zero, the two possible states are (1,y,0,0,1+y), y in {0,1}.

For each further shell choose p,q in 0..18 and high incoming bits yn,vn. The literal column equations are
  q+vn=10*v+h,
  q+u=10*un+l,
  p+x=10*xn+l,
  p+yn=10*y+hn.
All digits and carries are normalized by ordinary divmod 10. The next state is (xn,yn,un,vn,hn), and the current target pair is (h,l). Induction over k-1 shells proves that every actual C target with width >=2k appears in prefixes(k). At width exactly 2k the shorter source has width 2k-1 and its center may coincide with the last chosen shell; ignoring the resulting equality/parity restrictions only enlarges the necessary language. We never assert realizability of these arbitrary prefix paths.

For a width >=2k ordinary integer with outer pairs (h_i,l_i), let s_i=h_i+l_i. The next low k digits come from adding the s_i in order with initial carry zero. The next high k digits come from adding them in reverse order starting from the actual carry into the high block. This carry is one bit. If the high block overflows, prepend 1 and drop its last digit, because the true canonical width increases by one. This is exactly step_exterior. Allowing both possible bits can only enlarge the image, hence repeated advance overapproximates every actual orbit. Width never decreases. No width ceiling, invented middle digit, or assumption about independent true center carries is used. The test is a sound finite exterior exclusion, not a search over decimal seeds.

## Three-shell arithmetic cross-check

Use (H,L) for numeric high and low blocks of length three. For a cross-width target, q_1 and p_1 lie in the already proved four second-coefficient pairs (p_1,q_1)=(0,1),(9,0),(10,1),(11,2). With a,b actual incoming high carry bits, the short and long high blocks must satisfy
  H=110+p_1+a=100+10*q_1+q_2+b,
  L=(1+10*q_1+100*q_2) mod 1000.
Here 0<=q_2<=18, 0<=a,b<=1. Solving these four linear cases gives exactly the twelve necessary block pairs in verify.py. For any physical width >=6 the next block pair is
  raw=H+rev_3(L)+c,
  H'=(raw div 10 if raw>=1000 else raw),
  L'=(L+rev_3(H)) mod 1000,
where c is the actual high incoming bit. Thus the three-shell result can be independently replayed without the joint prefix automaton.

## Finite certificate and consequences

verify.py is an exact arbitrary-width finite-state checker. The six-shell initial enclosure has 351 prefixes, 37 of type H with second pair (1,0). At clocks 1..16 the reachable-state counts are
702,1404,2808,2976,3794,4077,6272,6709,10162,14151,17451,21398,30167,34342,40052,46843.
Intersection with the initial enclosure is empty except at t=12, where there are exactly two possibilities, both with second pair (1,1):
((1,1),(1,1),(0,0),(0,0),(0,0),(0,0))
((1,1),(1,1),(0,0),(0,0),(0,0),(1,0)).
Starting outside H gives no intersection even at t=12. Therefore an actual t=12 event cannot be followed by another event at any positive gap <=16. This is a global obstruction to a narrowly specified class of fast merger networks, not a claim that unequal-clock weighted selector certificates are impossible.

The required pivot is longer-gap or non-immediate-parent joins; the obstruction supplies a necessary timing/role restriction but no nonempty closed class. The actual existence problem remains open. Lean source status is separately labeled; no successful compiler or kernel receipt has been obtained in this environment.
