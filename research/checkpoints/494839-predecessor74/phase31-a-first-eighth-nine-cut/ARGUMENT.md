# Original A1 eighth9 crossing cut

Status: complete Lean source; independent source review, native compilation, replay and endpoint audits remain pending.

The only hypotheses are original caps, b=0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], Q25.take5=[8,12,10,1,1]. Qs denotes the actual original row at b+s; Hs(k) is its actual omitted-suffix high carry. No extra width or carry choice is assumed.

The reviewed predecessor ed63 with final descriptor 2476d58b8bb781bcb933f49f6f9a519c87e82935 derives width>=9 and paired eighth profiles. If Q21[7]=9, its earlier profile gives H21(8)=1,Q22[7]=9,H22(8)=1,Q23[7]=4. Its corresponding forward profile then gives H23(8)=1. The separate reviewed unique-prior API supplies actual21.take7=[9,5,13,6,7,7,6] and actual22.take7=[18,11,6,13,14,14,13].

Put n=Q21[8],a=H21(9),y=Q22[8],d=H22(9),x=Q23[8],c=H23(9). The actual21 depth9 equation is n%10+(n+a)%10=y and actual recurrence gives (n+a)/10=1. The source bound is n<=18 and a<=1. At the genuine n9/a1 crossing the output is9. Otherwise n>=10 and both terms normalize to give y=2n+a-20<=17. Thus y<=17 without discarding the coefficient9 crossing.

The actual22 depth9 equation has its low incoming carry1 and high header9: (y+1)%10+(9+(y+d)/10)%10=x. Its recurrence gives (y+d)/10=1, so x=(y+1)%10. Since d<=1, y>=9, and the previous bound y<=17 yields x<=8. But actual H23(8)=1 requires (x+c)/10=1, while c<=1 comes from the actual23 depth9 partial edge. This is impossible. All three carries come from their distinct original rows; width9 already supplies all strict index8 recurrences.

The second endpoint removes only this first earlier crossing from the predecessor disjunction. The five remaining (Q21[7],H21(8),Q22[7],Q23[7]) tuples are (10,0,0,4),(10,1,1,5),(11,0,2,6),(11,1,3,7),(12,0,4,8). Thus Q22[7]<=4; actual H22(8)<=1 and the actual index7 recurrence force H22(7)=0. The original forward profiles remain available from their unchanged source theorem. H26(6) is unspecified and no whole-A1 exclusion is asserted.

Six complete structural declarations are byte-exact copies of ed63. Two small scalar lemmas and two public actual-row/composition proofs are new. The old symbolic argument a4bb671288de3da010aac9e0b45ac73ae7120d8a is preserved as history; its then-pending prerequisite status is superseded by the explicit final dependency binding here.

No odd-clock stationary-nine theorem, fresh inlet, finite census, solver, native execution, archive access, cache or ledger mutation, or ref mutation was used.
