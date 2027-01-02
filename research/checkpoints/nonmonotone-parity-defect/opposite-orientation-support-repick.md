# Opposite-orientation parity defect: controlled amplitude and support swaps

Finite safe-component construction only. Original decimal reverse-add f(n)=n+reverse10(n). No all-time recurrence or unbounded component is asserted.

Let x=10, U_l=(x^l-1)/9; m,u even, u>=4, i odd with u+5<=i<m/2-3, j=m-1-i, v=m+1-u, g=j-i>=7. Set I=x^i,J=x^j,A=x^u,V=x^v,W=x^m. Let complementary B have one rising switch at u (even lane), v (odd lane), i.e. b_k=1 iff k>=u for even k or k>=v for odd k, 0<=k<m. Put R=U_m-B, H=x^v U_u, core z0=99(6U_m-3B), z_t=f^t(z0). The core has z1 palindrome and is NOT a safe source. Perturb with opposite orientation B*=B+I-J, actual n0=99(6U_m-3B*), n_t=f^t(n0).

## Exact first two clocks
Full-width quotient normalization for 99E uses q_k=e_(k-2)-e_k, beta_k=[q_k-beta_(k-1)<0] and digit d_k=q_k-beta_(k-1)+10 beta_k. For quotient E of true width l and 99E true width l+2, f(99E)/99=E-R_l(E)+B*, where B*=sum beta_k x^(l-k), k=0..l. This is the original literal reversal.

Core E1c=z1/99=3(R-B)+H. Perturbing the even/odd bits at i,j gives extra first borrow interval [i+2,j+1], reflected x^i U_g. Hence
  n1=z1+99[-6I+6J+I U_g].
In actual quotient E1, local normalized differences from core are +5 at i (old2→7), +1 on [i+2,j-1], -4 at j (old7→3), +1 at j+1; i+1 unchanged. The relative lag2 beta gains are [i,i+1], [i+3,j-1], {j+2}; relative reflected gain is x^j(1+x)+x^(i+2)U_(g-3)+x^(i-1). The reversed digit change is 5J+x^(i+1)U_(g-2)-4I+x^(i-1). Thus
  n2=z2+99[-12I+12J+I U_g]=z2+1199(J-I).
Core z2=2z1, but n2-2n1=-99 I U_g<0, so n1 nonpal.

## Core digit geometry used below
Digits listed LSD first; ^ denotes repeat count. The true quotient width of z2,z3 is m+1 and z4,z5,z6 is m+2. Their exact normalized quotient digits:
- z2/99: low 6^u, alternating even4/odd5 from u through v, 5 from v+1 through m-1, final1 at m.
- z3/99: 51 2^(u-2) 0^(m-2u+1) 9^(u-1) 5.
- z4/99: 02 3^(u-2) 0^(m-2u+1) 7 8^(u-2) 11.
- z5/99: 90 5^(u-2) 3 0^(m-2u) 75 6^(u-3) 02.
- z6/99: 70 9^(u-2) 6 0^(m-2u) 40 2^(u-3) 04.
These rows follow from the same full quotient identity; beta intervals respectively for z2,z3,z4,z5 are:
  [0,u-1] union [v+1,m-1];
  [0,1] union [3,u-1] union [v,m-1];
  [1,u-1] union [v,m-1];
  [0,1] union [3,u-1] union [v,v+1] union [v+3,m-1] (empty intervals omitted).
The guard ensures every local modified column is separated from the nonzero core cap when it is in the zero stock. No core time after z6 is used.

## Independent coefficient repicks and exact support shift
For quotient axis l-1, write S_{p,q}=x^p U_(q-p+1) on a pal interval p+q=l-1.

1. At n2, subtract 99 S_{i,j+1}. This yields M2=z2+99(-12I+J), both true width m+3. E2 local digits before shift: i,i+1=(4,4), middle core alternating +1, j,j+1=(6,6), d3 initial core alternating even4/odd5. Subtract1 throughout [i,j+1] is carry-free, changes lag2 q only at i,i+1 (+1) and j+2,j+3 (-1), preserving beta: the latter q are 2,1 before and 1,0 after. E-R(E) unchanged. Thus f(M2)=f(n2)=n3. The high pulse is reduced from12 to1.
In M2 the quotient digit differences against z2/99 are -2 at i, -1 at i+1, +1 at j. Relative beta gains [i+2,j+1] reflect to [i+1,j]. Hence
  n3=z3+2288(J-I).
This follows from the quotient relative expression 22(J-I)+10 I U_g.

2. At n3 quotient (width m+1), the defect relative to zero core has literal local digits i..j+1: 88 0 1^(g-3) 32. Subtract 2 S_{i,j+1} in quotient, yielding M3=z3-2266I+88J, local 66 8^(g-2) 00. This normalization DOES involve borrow. Digit delta yields
  Delta(E-R(E)) = x^(i+1)+x^(i+2)-x^(j-1)-x^j.
Relative beta changes + at i+2,i+3 and - at j,j+1. Their reflection is the exact negative of this delta, so f(M3)=f(n3)=n4. Against zero-core z3, E-R(E) at M3 differs by 66(I-J), and beta 1 on [i,j-1] gives reflected x^(i+3)U_g. Thus
  n4=z4+4466(J-I).
Actual width has increased to m+4.

3. At n4 quotient (width m+2, axis m+1) local digits are 66 0 1^(g-3) 54. Subtract 2 S_{i+1,j+1}, obtaining M4a local 64 8^(g-2) 22. Exact Delta(E-R(E))=x^(i+2)+x^(i+3)-x^j-x^(j+1); beta changes +(i+2,i+3), -(j,j+1) reflect to the exact negative. Thus same-next. Then subtract 2 S_{i+2,j} carry-free, yielding M4b local 64 6^(g-2) 02. Beta unchanged: q_(i+2)=0 holds1, q_(i+3)=-2, q_j=6,q_(j+1)=4 reset/hold0. Both palindrome shifts in the same actual quotient axis. Numeric
  M4b=z4+2046(J-I).
Both pulse amplitudes reduced below the previous 2288, in the same actual safe component. The whole local stock interval is retained.

4. In M4b extend actual support using two reflected borrow swaps. Its local i..j+2 digits are 64 6^(g-2) 020, beta1 on [i,j-1]. Add +1 to pal pair i,j+2 and +1 at j+1. Then beta i+2 flips1→0 (q=1), j+2 flips0→1 (q=-1), all other beta unchanged. Delta(E-R)=-x^(i+1)+x^(j+1), exactly canceled by reflected beta. Result
  N'=z4-1947I+12936J.
Next add +4 to pal pair i+1,j+1 and -1 at i+2. Beta i+3 flips1→0 (q=2), j+1 flips0→1 (q=-1), others unchanged: at i+4 q=-1 restores1; at j+2 q=-1 retains1. The anti difference is precisely canceled by reflected beta swap. This yields
  N''=z4-7887I+16896J
with actual local digits 785 6^(g-3) 071. All f(M4a)=f(M4b)=f(N')=f(N'')=f(n4)=n5. Reframe I'=10I,J'=10J:
  N''=z4-788 I'+1689 J' -7I+6J.
True quotient axis restored in the main support labels i'+j'=m+1; the gap g unchanged. The residual is bounded but NOT discarded. This is a local expansion/reembedding, not a repeating global role.

5. Against core z4, at M4b E-R(E) differs by 626(I-J), and relative beta1 on [i,j-1] reflects to x^(i+4)U_g. Hence
  n5=z5+48026(J-I).
On restored labels I',J', this defect is 4802(J'-I')+6(J-I), a pure antisymmetric residual. At n5 quotient the normalized local digits are 6260 1^(g-4) 584. Subtract 2 S_{i,j+2} and 2 S_{i+3,j-1} to get M5 local 404 6^(g-3) 262 (same physical width). The combined normalized E-R delta is x^(i+2)+x^(i+3)-x^j-x^(j-1); relative beta +(i+3,i+4), -(j,j+1) reflects to its negative. Therefore f(M5)=f(n5)=n6 and
  M5=z5+26004(J-I)=z5+2600(J'-I')+4(J-I).
This independent amplitude repick bounds the residual in this finite role; it is not an inductive closure of the whole cap and stock.

## Full original safety and true widths
Rows n0,n1,n2,n3,n4,n5,n6 have widths m+2,m+2,m+3,m+3,m+4,m+4,m+4; M2,M3 width m+3, all M4 repicks/N'/N'' and M5 width m+4. Outer caps do not change in repicks; all are separated by the guard from the core nonzero caps. n0 leading3, units4; n1 safe by n2-2n1<0; n2/M2 leading1 units4. n3/M3 leading59 and ending85, hence not palindrome. n4 and its repicks have leading1 and ending0, nonpal. n5/M5 start2045 and end5391 (u>=4); n6 starts398 and ends793, nonpal by third digit. All exact common-next vertices safe. Local checker validates 1,120 parameter triples and all row/repick widths, safety, and identical next.

The alternating defect architecture still lacks a reusable whole-cap renewal: the core zero stock shrinks from m-2u+1 at z3,z4 to m-2u at z5,z6. A separate Pal1 reembedding of N'' is under research; no unbounded component claimed here.
