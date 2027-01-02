# Pal1 185 high-tail, shorter G source (finite actual alias)

For every true k-digit X beginning 185 (k≥3), define the odd palindrome
P=X | 9 | reverse_k(X), where | means decimal concatenation. Set L=2k+1 and N=(X+1)10^(k+1)−1. This is literally X followed by k+1 nines. Its true width is L. The other representative, 10P, has width L+1.

The original reverse-and-add map satisfies the following exact identities:
- f(N)=(10^L−1)+P, a genuine growth of width L+1;
- f²(N)=11P=f(10P).

The first equality follows by ordinary padded reversal of the two blocks. The second uses that P is a genuine palindrome with nonzero units1: subtracting one changes only its reflected leading digit. All four values N, f(N), 10P, and 11P are nonpalindromic. In particular 11P lies between 2·10^L and 3·10^L, so its head2 differs from its units1. The width/safety/identities are proved in the original definitions by PalHighTailAlias.lean, all six endpoints strict Lean 4.19 and official independent kernel checked.

Application to the independently established Pal1 185 centered defect role: with its parameters m,u,i,j=m−1−i, the half excluding center is X=185 9^(u−3) 13 0^(i−u−2) 4365 9^(m/2−i−3), so the shorter actual source simplifies exactly to
N=186·10^m−87·10^(m+1−u)+4366·10^j−1.
The theorem also applies to the marker/center deformation of this family whenever the half still begins185 and its actual center is9. This affords a finite unequal-age common-future repick but does not provide a return to an independently wider source or an unbounded component.

No recurrence or Lychrel existence claim is made.
