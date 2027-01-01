# Reflected binary-carry reduction and unbounded-charge nonclosure

Status: mathematical derivation, not a Lean kernel replay and not a Lychrel existence proof. Independent of the staggered-wall search. Source: main checkpoint commit 8b01f7f7eee3053aca0653e3dca267781875aee1, signed corridor blob 685ed2064c6d18d8196a61355b9b8c125f4ab9be.

## 1. Exact global representation

Let N=11K>0, L=width(N), M=L-1. Pad K to M digits a_i (little endian), a_{-1}=a_M=0. Let c_0=0 and c_{i+1}=floor((a_i+a_{i-1}+c_i)/10) for 0<=i<=M. In particular c_1=c_{M+1}=0. Put k_i=c_{M-i}, k_{-1}=0, q_i=a_i+a_{M-1-i}. With H=rev(N)/11, its exact M-digit padded digits are
h_i=a_{M-1-i}+k_i-k_{i-1}.
To see digit admissibility: a transition c_j=0,c_{j+1}=1 requires a_{j-1}>=1; c_j=1,c_{j+1}=0 requires a_{j-1}<=8. Thus 0<=h_i<=9 even with the genuine leading padding. Evaluating the reversed digit polynomial gives H=rev_M(K)-9 sum_i k_i 10^i. The expression for h_i follows by telescoping; the boundary k_{M-1}=c_1=0 eliminates a spurious high digit. Thus K'=K+H exactly.

Let u_i be ordinary binary addition carries of K+H, u_0=0. Let b_i be the repository signed carries b_0=0, b_{i+1}=floor((q_i-9k_i+b_i)/10). Then b_{i+1}=u_{i+1}-k_i by induction and the equality
q_i-9k_i+b_i = a_i+h_i+u_i-10k_i.
So the proposed barrier T_i=b_i+b_{M-i}>=0 is exactly the pointwise domination of reflected multiplication-carry pairs by reflected binary addition-carry pairs (with b_0=0). In particular it does not force b_i>=0. Writing C=sum_{i=1}^M c_i and B=sum_{i=1}^M b_i, the exact digit sum relation is s(K')=2s(K)-9(C+B), and sum_{i=0}^M T_i=2B. These include an added leading digit b_M=1 if present.

## 2. Independent all-width palindrome criterion check

Write d_i for the virtual M output digits. Let S_i=sum_{r<i}(d_r-d_{M-1-r}); the corridor gives S_i congruent to b_M-T_i mod 9, with -2<=T_i<=2. Assume all T_i>=0 and N'=11K' is a palindrome. Let e=width(N')-width(N) in {0,1}. For a palindrome product with padded quotient width w=width(N')-1, the identity in section 1 applied to H'=K' gives true reflected prefix skew S_i^full=c'_{w-i+1}, where c' is the multiplication-carry stream of K'. This follows by telescoping c'_{w-r}-c'_{w-r+1}, using c'_{w+1}=0.

* e=0: w=M, b_M=0 (K'<10^M). S_i=c'_{M-i+1}. The congruence forces c'_{M-i+1}+T_i=0 because its range is [0,3]. Hence every c' vanishes, including if K' has a padded zero.
* e=1 and width(K')=M (delta=0): the palindrome N' begins and ends in 1, and the quotient has leading digit 9 and units digit 1. With b_M=0, k_{M-1}=0, the outer equations give 8=9k_0+10b_1+b_{M-1}. The only admissible solution is k_0=1, b_1=0, b_{M-1}=-1, contradicting T_1>=0.
* e=1 and width(K')=M+1 (delta=1): b_M=1 and d_M=1. The true product begins 1, so c'_{M+1}=c'_{M+2}=0. For 1<=i<=M, removing the added leading digit gives S_i=S_i^full+1-d_{M-i}=c'_{M+2-i}+1-d_{M-i}. Consequently T_i congruent to d_{M-i}-c'_{M+2-i} mod 9. Suppose any multiplication carry exists and take the maximal j with c'_j=1, so 2<=j<=M. With i=M+2-j, the congruence at i-1 and c'_{j+1}=0 imply d_{j-1} is in {0,1,2,9}. But c'_j=1 and c'_{j+1}=0 imply d_{j-1}<=8, so d_{j-1}<=2. At i, the congruence forces d_{j-2} in {1,2,3}. Then d_{j-1}+d_{j-2}+c'_{j-1}<=6, contradicting c'_j=1.

This proves the stated exclusion criterion mathematically for every actual width, not global preservation.

## 3. Arbitrary-width nonclosure with arbitrarily large compensation and multiplication charge

For every integer r>=2, take the finite decimal quotient
K_r = 1433 (2 repeated r times) (8 repeated r times) 3390.
M=2r+8 and g=0. All index formulas below are for this actual width.

The multiplication carries are precisely c_3=1 and c_j=1 for 5<=j<=r+5. Thus C=r+2. Directly from the mirrored digit sums,
q = [1,13,6,6, 10^(2r), 6,6,13,1]
(where the exponent denotes word repetition, not a numeric power).
The reversed multiplication carry support is {M-3} union [r+3,2r+3].
Substituting into the signed recurrence gives exactly:
  b_2=1;
  b_j=1 for 5<=j<=r+3;
  b_{M-2}=-1;
  b_{M-1}=1;
  all other b_j=0.
The unique negative carry is compensated by b_2, so all T_i>=0 and sum T_i=2r, with arbitrarily large multiplication charge r+2. Both true widths are unchanged in this step. The exact next quotient is
K'_r = 2276 (1 repeated r times) 2 (1 repeated r-2 times) 06731.

For K'_r the multiplication carries are precisely c'_3,c'_4,c'_{M-2},c'_{M-1}=1. Therefore its charge is 4, not zero. The next signed recurrence has q'_0=3,k'_0=0 and q'_1=5,k'_1=1, giving b'_1=0 and b'_2=-1. At the reflected column M-3, q'_{M-3}=14,k'_{M-3}=c'_3=1. Since b'_{M-3} in {-1,0,1}, the next carry b'_{M-2}=floor((5+b'_{M-3})/10)=0. Thus T'_2=-1 for every r>=2. This is an exact infinite counterexample family to inductiveness, not a sampled assertion. Example r=2: K=143322883390, K'=227611206731.

Independently checked the formulas with exact original integer reversal and both carry descriptions for all 2<=r<=200. The proof is symbolic for all r>=2; the finite run is only a consistency check.

## 4. Consequence and remaining work

Nonnegativity, nonzero charge, even arbitrarily large total compensation and arbitrarily large initial charge, are insufficient as global induction hypotheses. An invariant must preserve the placement of compensated signed borrows, not just their total amount, and exclude the explicit reflected-index-2 failure above. The binary carry reduction permits a global interval formulation using u_i=1 iff (K mod 10^i)+(H mod 10^i)>=10^i; this retains all widths and finite roots. No closed subfamily or finite all-time Lychrel seed established in this checkpoint. No formal Lean replay available in this agent environment.
