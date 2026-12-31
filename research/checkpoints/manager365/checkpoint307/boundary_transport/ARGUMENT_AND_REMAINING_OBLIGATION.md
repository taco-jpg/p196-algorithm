# SAME-history boundary transport 和 bounded first exit

Status: SOURCE_ONLY_UNCOMPILED. The selected sources are additive to the
immutable shifted-phase packet 22d2cf611ccb86df9a9e0c685cd92ae1131aba80.
No parser, elaborator, kernel, native/provider, parameter sweep, or ref action
was performed.

## Exact carry boundary

Write K_i = 4 c_r(i) + 2 c_u(i) + c_v(i), using the actual carry functions.
The new definitions are
F_i = 4(K_i + K_(i-1)) + 4 c_q(i) + 2 c_h(i) + c_p(i),
B_i = 4(K_(W-1-i) + K_(W-i)) + 4 c_q(W-i)
      + 2 c_h(P-1-i) + c_p(P-1-i).

Thus AncestralIn_i = F_i+B_i. For 0<i<W 和 P=W+1,
AncestralOut_i = F_(i+1)+B_(i-1). The separate positive-index 和
physical-room hypotheses justify every Nat subtraction. All symbols
remain exact functions of the retained r/u/v/q/h/p words.

For e=s+n, arbitrary n, the induction proves
sum(I,s,n+1)+F_(e+1)+B_(s-1)
= sum(O,s,n+1)+F_s+B_e.
Combining the already supplied 32-scale interval identity gives
sum(g,s,n+1)+9 sum(O,s,n+1)+F_(e+1)+B_(s-1)
=32(r_(s-1)+r_e+2 sum(r,s,n))+F_s+B_e.
The whole previous AncestralIntervalBalance is the first conjunct.
No carry expression is replaced by a freely selected bounded number.

## The two true initial phases

At the retained high phase i, q_i=17, u_i=9, v_i=18. The exact maps
derive c_r(i)=1, beta_r(i)=0, c_u(i)=beta_u(i)=0,
c_v(i)=0, beta_v(i)=1. Let c=c_r(i+1), the actual carry.

| phase | a_i | r_i | c | F_(i+1) | B_i |
|---|---:|---:|---:|---:|---:|
| high source | 14 | 4 | 0 | 24 | 15 |
| retained nine | 9 | 9 | 1 | 40 | 15 |

In particular r_i=4+5c 和 F_(i+1)=24+16c. Applying the boundary
identity at s=i+1, with the supplied n preceding nine cells 和 exit
e=i+1+n, yields the exact arbitrary-length law
9n+g_e+9 sum(O,i+1,n+1)+F_(e+1)
=32(4+r_e+2 sum(r,i+1,n))+176c+9+B_e.
The coefficient 176 is 32*5+16; the offset 9 is 24-15.
This preserves the changed reflected inlets. It does not assert that
TwoTenAt repeats or that the boundary difference is monotone.

## A uniform obstruction for the high-source phase

The proof is at an arbitrary cut i, with i+2<L, the whole growing
a->r map 和 the same three nongrowing maps. Suppose c_r(i+1)=0.

If the supplied next cell j=i+1 is a growing-coupled nine, its r/u
reflected zero cuts first give r_j<=4. The genuine a->r equation is
r_j+10 c_a(j+1)=a_j+5+beta_a(j).
Its true forward 和 reflected recurrences force
a_j=9, c_a(j+1)=1, beta_a(j)=beta_a(j+1)=0, r_j=4.

The exact r->u map gives u_j=8 or 9. In the u_j=8 branch, the full
downstream nine constraints force v_j=17, q_j=15, h_j=14, p_j=9,
beta_u(j+1)=1 和 beta_v(j+1)=0. The next actual a column, together
with beta_r(j+1)=0, forces r_(j+1)=9 和 u_(j+1)=18. Then
v_(j+1)>=16 contradicts its actual reflected zero carry. This is a
complete physical-map contradiction, independent of a following band.

The remaining u_j=9 branch is forced:
a_j=9; r_j=4; u_j=9; v_j=q_j=18; h_j=17; p_j=14,
with all 22 clauses of HighFourteenFollowing, including
c_h(j+1)=1, beta_h(j+1)=0, c_p(j+1)=beta_p(j+1)=1.
These are proved outputs, not added caller inlets.

At the next actual column, the q->h equation with q_j=18 forces
h_(j+1)>=8. Its reflected h inlet gives h_(j+1)<=9.
A further growing-coupled nine would force p_(j+1)=14, incompatible
with both h values 和 their exact nongrowing equation. Thus three
consecutive supplied nine cells starting at i cannot occur in this
phase.

If the same supplied low exit is at j+1=i+2, its p carry equality
和 g<=4 give p_(j+1)<=11. The h value 8 would instead give p>=17.
Consequently h_(j+1)=p_(j+1)=9 和 g_(j+1)=0.

For an arbitrary supplied exit e=i+1+n with the supplied before-band,
the theorem concludes n<=1; when n=1, h_(i+2)=p_(i+2)=9 和
g_(i+2)=0. This is a uniform first-exit obstruction, not a new
fixed-prefix catalog or a new selected return.

## Original-nine composition

The original nine binders are byte-identical to retain_same_ten_shifted_phase.
That parent is called once. Its entire result is the first conjunct,
和 its full literal body, all branches 和 the chosen w/W 和 v/u/r/a
witnesses are reconstructed unchanged.

The new room 8<L is internal. The retained growing join gives L>=7;
P=W+1 和 W=L+1 are the same physical widths. If L=7 or 8, the
already retained NineBandAt P g 4 lies at the true odd or even center,
respectively. The existing center theorem excludes both cases.
No caller width, age, carry, following-band, or history hypothesis is added.

In the q4=17/u5=2 arm, the parent supplies the high phase at i=6.
The supplied original first exit is 3+k, with k>=4. Set n=k-4.
The new relation is
9(k-4)+g_(3+k)+9 sum(O,7,k-3)+F_(4+k)
=32(4+r_(3+k)+2 sum(r,7,k-4))+176 c_r(7)+9+B_(3+k).

If c_r(7)=0, k<=5. If k=5, h8=p8=9 和 g8=0.
If k>=6, the a6=14/r6=4 arm is impossible; the same source must
satisfy a6=r6=9, c_r(7)=1, c_a(7)=0 和 beta_a(7)=1.

Every supplied FirstGReturn is reused. The entire RetainedPostReturn
conclusion remains. For returnIndex<W the new boundary law reaches
that same return cell. At returnIndex=W, it stops at W-1, the last
valid ancestral interior cell, while the original physical endpoint
clause remains. The distinct returnIndex+1=W endpoint remains inside
the unchanged post-return record. No interior formula is applied at W.

## Remaining obligation

The a6=14/r6=4 arm survives only at the two short supplied exits:
3+k=7, or 3+k=8 with h8=p8=9/g8=0. The a6=r6=9 arm survives,
including longer supplied nine bands. The q4=8 和 u5=1 arms are
unchanged. This packet excludes the high-source arm for every supplied
exit at 9 or later; it does not exclude that arm unconditionally.

The boundary law exposes the actual phase 和 endpoint terms, but it
does not supply a sign or parity law for the remaining actual O sequence
that would contradict every surviving first-return endpoint. No
independent-port satisfying assignment is promoted to a complete word
or an actual196 occurrence. Further work must use the retained physical
maps or seed-specific history to constrain those remaining terms.

## Prior-art 和 verification scope

The exact existing seed telescope 5d4328c15d782086d883a1385e46294c67e53218
was inspected. Its alternating/mod11 seed argument is neither imported
nor duplicated. The new law is the nonalternating actual carry boundary.

All new public definitions 和 theorems have complete imported type/body,
ordered-argument 和 axiom-request audits: raw14/186, Actual5/41,
new19/227, inherited+new172/1272 with95 full body assertions.
These are source requests, not observed Lean axiom outputs.
