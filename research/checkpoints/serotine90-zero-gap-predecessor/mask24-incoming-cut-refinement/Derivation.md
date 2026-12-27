# Mask24: a stricter SAME-row incoming profile

**Status:** source only; native compilation 和 kernel replay are pending.

The fixed target prefix is
\[
(t_0,\ldots,t_6)=(10,4,6,6,13,16,8).
\]
The public caller retains three complete physical edges
\(x\to p\to q\to t\), their exact next-width equalities, 和 admissibility
of \(x,p,q\). The generic hypothesis \(T\ge8\) yields
\(Q\ge7,\ P\ge6,\ X\ge5\); the intended existing actual context has
the stronger target width \(S\ge22\). Every coefficient used by the new
argument is inside its physical row.

## Preserved incoming classification

The existing full19 theorem is called once with its bits \(e=1,f=0\).
Its nongrowing branch remains
\[
q_{0..6}=[5,2,3,3,6,18,3],\qquad Q=T,
\]
with low cuts \([0,0,0,0,0,0,1,0]\) 和 reflected cuts
\([0,0,0,0,0,1,0,1]\).

In the growing branch \(Q+1=T\), the actual reflected cuts are
\([1,1,a,b,c,d,z,r]\), all six named quantities are bits, 和
\[
q_{0..6}=[9,14,1+9a,5+9b,8+9c,8+9d,9z].
\]
The low cuts remain \([0,0,1,a,b,c,d,z]\), with \(z\le d\) 和 \(z\le r\).
The new conclusion is solely
\[
c\le b,\quad\text{that is}\quad
\operatorname{carry}(q,Q-4)\le\operatorname{carry}(q,Q-3).
\]
These bits belong to the predecessor \(q\); they are not a re-selection
of the six oldest-row bits that name mask24. Both first-edge clocks remain.

## Obstruction for the discarded carry case

Only \(b=0,c=1\) needs exclusion. It gives the SAME \(q\) prefix
\[
[9,14,1+9a,5,17],\qquad a\le1.
\]

First consider the physical predecessor \(p\). A growing \(p\to q\)
would have \(p_0=18\). Writing \(H_j=\operatorname{carry}(p,P-j)\),
the next two folded emissions force
\[
a=1,\quad p_1=5+9H_1,\quad p_2=5+9H_2,
\]
with the corresponding low cuts \(H_1,H_2\).
The fourth emitted coefficient, \(q_3=5\), then forces
\(p_3=9H_3\) 和 low cut4 equal to \(H_3\).
If \(H_3=0\), the delayed contribution at coefficient4 is at most1.
If \(H_3=1\), the actual reflected recurrence forces \(H_4=1\),
so the delayed contribution is \((9+1)\bmod10=0\).
The ordinary contribution is at most9. Therefore this edge cannot emit
\(q_4=17\).

Thus \(p\to q\) nongrows. The exact folded equations now force:

| Position | \(p_j\) | Next low cut | Next reflected cut |
|---|---:|---:|---:|
| 0 | 4 | 0 | 1 |
| 1 | 17 | 1 | 0 |
| 2 | \(4a\) | 0 | \(a\) |
| 3 | \(2+10a\) | \(a\) | 1 |
| 4 | 18 | 1 | \(1-a\) |

In particular \(p\) has prefix \([4,17,4a,2+10a,18]\).

Finally use the retained physical edge \(x\to p\).
If it grows, \(p_0=4\) forces \(x_0=13\).
Its next delayed digit is at most4, 和 its ordinary digit is at most9,
contradicting \(p_1=17\).

If it nongrows, its first four cells force
\[
x_{0..3}=[2,8,10+2a,5a].
\]
The low cut at4 is0 和 the reflected cut at4 is1.
The next folded equation, with coefficient bound \(x_4\le18\)
和 bit carries, cannot emit18. This contradicts \(p_4=18\).
Consequently \(b=0,c=1\) is impossible, establishing the stated cut inequality.

## Evidence boundaries

The saved graph was only filtered for existing mask24 records.
No inversion algorithm, enumeration, local-model construction, or native
computation was run. Its retained growing paths provide no first-growth
exclusion 和 no evidence of actual196 occurrence.

The Lean source imports only the existing full19 module, whose sole
project dependency is Foundation. Two private Foundation-law wrappers
are copied literally from that module; three private symbolic lemmas
are new. The graph is not a Lean premise or proof certificate.
The full25 imported audit repeats the entire public statement.

A future original18 attachment may use the already retained rows
\(s,s_1,s_2,s_3\) for \(t,q,p,x\), respectively. No such wrapper is
included here, 和 no canonical row, time, or caller assumption is
added to an existing packet.

