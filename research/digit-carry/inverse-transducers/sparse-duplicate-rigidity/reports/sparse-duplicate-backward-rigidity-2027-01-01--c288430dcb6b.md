# Sparse duplicate backward rigidity and exact GF/FGF inverse families

2027-01-01. Independent analytical follow-up to the delayed duplicate pump source blob `61764c7543248965f98bbd720641fcb17881435b`. Original decimal reverse-and-add only. This is a paper proof, not a kernel-checked Lean file; no existence claim.

## Notation and exact inverse carries

Let T(n)=n+rev(n), with unpadded input width L. Let q_i=d_i+d_{L-1-i}, for i=0,...,floor(L/2)-1, where digits are least-significant first. An odd center is q_h=2d_h. F means unchanged width, G means width+1. All output digits are formed by ordinary carries c_0=0, c_{i+1}=floor((q_i+c_i)/10) on the full reflected raw sequence.

For prescribed numerical target y and candidate source width L, let a_i=c_i, b_i=c_{L-i}; a_0=0 and b_0=0 (F) or 1 (G). Comparing the two mirrored columns gives
```
10 a_{i+1}+b_{i+1} = y_{L-1-i}-y_i+10 b_i+a_i
q_i = y_i+10 a_{i+1}-a_i.
```
The right side must be in {0,1,10,11}; it uniquely determines the two next carry bits. Require 0<=q_i<=18, and a_h=b_h at an even seam. At an odd seam require q_h=y_h+10b_h-a_h in {0,2,...,18}. Thus for a specified source width the raw inverse is unique if it exists. An actual positive source also requires a nonzero most significant digit. Every raw word used below has that property realizable. A G result has leading digit 1, so a target whose leading digit is not 1 necessarily has an F predecessor only.

## 1. Reachable sparse alias rigidity

For any m>=5 put X=10^m, A=91*10^(m-2)+8 and D_m=A*(X+1). Its width is 2m. The folded raw word is R=[17,1,0^(m-4),1,17]. There are precisely 16 numerical aliases with this word: the four nonzero pair sums each have two digit splittings, the others one; all have nonzero leading digit.

Every such alias has leading digit 8 or 9, so its predecessor must have width 2m. Apply the inverse equations to a hypothetical target alias, starting at (a,b)=(0,0). The complete forced digit/carry sequence is:

| Pair position | (low target digit, high target digit) | Next (a,b) | Source q |
|---|---|---|---|
| 0 | (8,9) | (0,1) | 8 |
| 1 | (0,1) | (1,1) | 10 |
| 2 through m-3 | (0,0) | (1,1) | 9 |
| m-2 | (1,0) | (1,0) | 10 |
| m-1 | (9,8) | (0,0) | 8 |

At each nonzero pair the other orientation makes the right side fall outside {0,1,10,11}. The even terminal is exact. These forced digits form precisely D_m, with inverse folded word Q=[8,10,9^(m-4),10,8]. Q has actual positive digit realizations. Its first pair has 8 valid splits with leading digit nonzero, the inner 8 has 9, both 10s have 9 each, and each 9 has 10. Thus D_m has exactly 8*9^3*10^(m-4) immediate positive predecessors.

The common successor of the 16 sparse aliases is T(D_m)=(A+rev_m(A))(X+1). It has width 2m+1, first digit 1, last digit 7 (raw outer sum 17). No F predecessor of width 2m+1 exists: its first inverse carry RHS would be 1-7=-6. Therefore its complete positive predecessor set consists of exactly the original 16 aliases (unique G raw inverse). There is no cross-width alternative and only D_m among the 16 has a positive predecessor. In particular arbitrary alias replacement cannot splice a second reachable sparse checkpoint into the orbit.

## 2. Exact GF inverse class (all m, not just the pump congruence)

The intermediate even word must have folded raw Q above. The GF source has odd width 2m-1. Use indices i=0,...,h=m-1, including the true raw center q_h. Where q_i != 9, its outgoing low and high carries coincide with beta_i=1[q_i>=10]; define z_i=q_i-9 beta_i. With the growth carry and q_0=17, the new even folded word has Q_0=8; at every subsequent pair where both neighboring old raw columns differ from 9,
```
Q_i=z_{i-1}+z_i.
```
This follows by adding the low column i and the high column reflected from i-1, with actual carry bits. The final equation uses the true odd center, not a padded or artificial center.

To justify completeness (no skipped q_i=9 cases), Q_0=8 forces q_0=17: the new leading digit is 1, and the old low output is 7; q_0=7 cannot cause growth. Inductively if q_{i-1}!=9, a hypothetical q_i=9 contributes Q_i=z_{i-1}+9-10 beta_{i-1}+b_i, where b_i is a carry bit. For i=1, z_0=8 and beta_0=1, giving 7 or 8, not 10. In the interior z_{i-1} is 2 or 7, yielding {z+9,z+10,z-1,z}, none equal to the required 9; the same alternatives exclude the penultimate required 10 for z=2 or 7. The center q_h is even, so cannot equal 9. This establishes the recurrence through the true center.

Its unique reduced solution is z_0=8, z_1=2, alternating 7,2 through index m-3, then:
- odd m: z_{m-2}=3, z_h=5;
- even m: z_{m-2}=8, z_h=0.

The exact source raw classes are q_0=17, each q_i (1<=i<=m-2) independently z_i or z_i+9, and q_h=14 (odd m) or 0 (even m). Conversely these assignments force all carries consistently and give Q by the displayed equations; the true center is even and the source has width 2m-1. Consequently T^2(n)=D_m with actual GF for every such digit realization, and there are no others with this calendar.

For each interior z in 1..8, the number of digit splittings over both alternatives is (z+1)+(10-z)=11. The first pair 17 has two valid splittings, and the center one. Hence exactly 2*11^(m-2) distinct positive GF predecessors. The intermediate numerical images number exactly 2^(m-2), by the unique raw inverse for a fixed source width. Every such image has leading 1 and trailing 7, so its G source width is forced (no competing same-width F source). These are all safe: raw 17 in the source and raw 9 in the intermediate are odd, whereas a numerical palindrome has even raw pair sums; D_m itself has raw 17.

## 3. Exact extra F inverse and free bit parameterization

Write h=m-1 and use z from section 2. To prepend an F step, the old odd-width folded raw word p has center p_h even. Its target is a GF source raw word r as above, whose paired entries are never 0, 9, or 18. No p_i can equal 9, since an old pair sum 9 produces a new pair sum in {0,9,18}. Thus beta_i=1[p_i>=10], u_i=p_i-10 beta_i in 0..8. F forces beta_0=0; set beta_-1=0. Exact reflected carries give
```
r_i=2u_i+beta_{i-1}+beta_{i+1} (0<=i<h)
r_h=2(u_h+beta_{h-1}).
```
Choose any beta_0,...,beta_h in {0,1}, subject only to
```
beta_0=0, beta_1=1, beta_{h-1}=m mod 2.
```
Put r_0=17. For 1<=i<h, choose the unique r_i in {z_i,z_i+9} with parity beta_{i-1}+beta_{i+1}; set u_i=(r_i-beta_{i-1}-beta_{i+1})/2, including i=0. These u_i are in 0..8 since 2<=r_i<=17, and parity fixes the endpoints of that range. Set u_h=6 if m is odd and 0 otherwise. Define p_i=u_i+10 beta_i. All actual low/high carry bits and the odd center agree, by the local carry law and the exterior F condition. Conversely the F equations force exactly these choices, including beta_{h-1} by evenness of p_h. Thus precisely 2^(m-3) distinct raw FGF source classes exist. Each has p_0=8 and can be realized with a nonzero leading digit. Each has p_1=11 or 15, an odd raw witness. This is an exact arbitrary-width inverse language, not a scan or an assumed clock.

## 4. General same-width duplicate inverse rigidity

If a positive n of width 2m has T(n)=A*(X+1) of the same width (X=10^m, A an m-digit integer), its full raw word is reflected. Let U,V be the base-X evaluations of its low and high halves (coefficients 0..18). Then U+XV=A(X+1), so X+1 divides U-V. The reverse halves give 9|(U-V), while |U-V|<=2(X-1). Since X+1=2 mod 9, the only possibility is U=V=A.

In fact the raw coefficient halves coincide. For low half coefficients q_i, d_i=q_i-q_{m-1-i} is antisymmetric with |d_i|<=18 and sum d_i*10^i=0. If nonzero, its first nonzero coefficient is divisible by 10 (reduce the divided equality mod 10); the last nonzero coefficient is its negative, magnitude at least 10. If its index is j, the magnitude of that term is at least 10*10^j, greater than the sum of all lower absolute terms 18*(10^j-1)/9. Contradiction. Hence the folded word is palindromic as a block.

This is not sufficient to replace the source by an actual numerical duplicate: when m is odd its middle block coefficient must be even, because a duplicated block's middle digit contributes twice. Conversely that parity condition (vacuous for even m) and a positive exterior pair allow a duplicate alias by independent digit splitting inside one block. In particular D_m for odd m>=5 has NO same-width numerical duplicate immediate predecessor: Q has middle entry 9. The delayed growth-flat macro avoids that obstruction by allowing a nonduplicate penultimate row.

## 5. Linear lower bound on every reachable sparse-to-sparse return

This is a global support argument, not a finite timer. For a true-width L integer define folded support E(n)={min(i,L-1-i): digit d_i!=0}. The raw support is the union of digit support and its reflection, so it has precisely the same folded support. Every nonzero output digit lies at an old nonzero raw position or one position higher: at a zero raw position a nonzero output needs an incoming carry, which requires a nonzero raw position immediately below (zero cannot propagate a carry). A new leading 1 arises similarly.

For delta in {0,1} and shift e in {0,1}, the two quantities in
`min(i+e,L+delta-1-i-e)`
differ by at most 1 individually from i and L-1-i. Hence each new folded support index lies within distance 1 of some old folded support index, including the new leading digit. By induction, E(T^t(n)) lies in the t-neighborhood of E(n).

Every sparse alias at m has E={0,1,m-2,m-1}. If T^t(n)=D_M for M>=m and t>=1, the penultimate folded support is the full interval [0,M-1] by section 1. A midpoint of the gap [1,m-2] lies at distance floor((m-3)/2) from the starting support. Consequently
```
t >= 1+floor((m-3)/2).
```
In particular no bounded-duration macro can carry arbitrarily wide sparse aliases to a larger reachable sparse checkpoint, irrespective of its F/G calendar. By section 1 every reachable member of the sparse raw family is the genuine duplicate, so changing aliases or selecting a different numerical preimage cannot evade this lower bound. A variable-time return is still possible in principle; this does NOT refute the native variable-time approach.

## Verification and remaining obligation

Independent exact Python integer spot-checks at m=5,6,43,71 verified all 16 sparse aliases (unique reachable one), the GF construction (all bit vectors for small m, three patterns at large m), and the FGF construction (all bit vectors for small m, three patterns at large m). The proofs above are uniform in m; tests are not the justification. Lean 4.19 was not available in this execution environment, so no kernel-pass assertion is made and no untested Lean source is added to main.

The backward class count is exponential but the classes have increasing actual width. A bounded-root argument still needs one fixed finite set of initial integers meeting safe ancestor chains of arbitrarily large rank (then finite pigeonhole gives an all-time safe root), or an explicit variable-time safe return. Neither follows from backward multiplicity. The exact image rigidity and support lower bound remove the proposed shortcut of freely selecting sparse aliases or using a bounded clock. No Lychrel seed has been proved here.
