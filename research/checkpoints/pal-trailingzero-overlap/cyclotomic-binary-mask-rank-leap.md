# Cyclotomic binary mask: arbitrary even minus-rank gain with fixed trailing exponent

**Scope.** Exact one-clock positive rank migration and a samefold ×9 source alias, not an infinite component. For s≥2k+1, k≥1, let P=10^s, R=10P, r=s+1, U_s=(P−1)/9, K=(R−1)(P−1), and z_k=(10^(2k+1)+1)/11. Then
N=(R−1) z_k U_s,
9N=z_k K,
f(N)=f(z_k K)=11·10^(s−1)(10^(r+2k)−1).
Both sources have true width L=2s+2k+1, and the shared successor has width L+1. All three are nonpalindromic.

Thus the old minus factor R−1 is replaced with a minus factor of exponent r+2k (arbitrary even gain). The pure cap exponent is s−1=r−2, unchanged; the new gap is 2k+2, not gap2. In the notation of the known adjacent product K_r, this gives z_k K_r in the component of K_(r+2k,r−1). It does not establish that z_k K_r lies in the component of K_r.

## Exact binary factorization and physical borrow

The alternating geometric polynomial z_k(x)=1−x+x²−...+x^(2k) evaluates at10 to z_k above. Multiplying by U_s(x)=1+x+...+x^(s−1), since s≥2k+1, gives a binary reciprocal polynomial C of length t=s+2k: coefficients 1 at the even indices and 0 at the odd indices on the first 2k positions, then all ones through index s−1, with the last 2k positions reflected. There are no decimal carries, so literal C=z_k U_s is a positive binary palindrome. In particular c_0=1,c_(2k−1)=0,c_(2k)=1.

For N=(R−1)C, use signed columns a_i=c_(i-r)−c_i (padded zeros outside 0≤i<t). These are anti-reflected across L=t+r. In the overlap r≤i<t, write i=r+j with 0≤j≤2k−2. The palindrome gives c_i=c_(t−1−i)=c_(2k−2−j)=c_j since the alternating border has equal parity at those reflected indices. Hence a_i=0 throughout the overlap. Below r, all a_i≤0; at i=0 it is −1. At i=t, a_t=c_(2k−1)=0; at i=t+1, a=+1. All subsequent a_i≥0. Therefore the exact ordinary borrow recurrence b_-1=0,b_i=[a_i−b_(i−1)<0] has b_i=1 exactly for i<ell=t+1 and 0 thereafter. In particular top incoming b_(L−2)=0 (since r≥4), so true width L. The same tape is valid under multiplying signed columns by 9, with allowed normalized digits and true width L (as in the independently reviewed binary-palindrome ×9 lemma). The two normalizations have identical full raw folds.

## Actual numeric successor

Writing normalized digit polynomial D=A+(10−x)B with A the anti-reflected signed-column polynomial and B=1+x+...+x^(ell−1) the actual outgoing borrow polynomial padded to length L−1, its numeric reversal at10 is −A(10)+99 B*(10), where B* is reversal padded to L−1. (The final top borrow is zero; reversing (10−x)B across length L gives (10x−1)B*.) Hence
f(N)=99 B*(10)=99·10^(L−1−ell)(10^ell−1)/9
=11·10^(s−1)(10^(r+2k)−1).
Equivalently this is a direct literal identity from the exact borrow tape. N has top1/units9, 9N has top9/units1, and the successor has top1/units0. None is palindrome. The real center is included by anti-reflection, with no virtual padding.

Finally K is divisible by 11 because one of consecutive s,s+1 is even, so
z_k K=(10^(2k+1)+1)(K/11).
This also expresses the same source as an overlapping plus-factor lift with arbitrary odd rank 2k+1, useful for possible composition but no independent recurrence established here.
