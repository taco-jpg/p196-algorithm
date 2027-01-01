# Cyclic debt for arbitrary repunit reembedding

2027-01-01. Independent analytical checkpoint. **Paper proofs; not a Lean-kernel-checked result or a decimal existence proof.** Uses the ordinary `Lychrel196.step n = n + reverse10 n`, with canonical decimal width and time-zero palindrome exclusion. The source definitions and original carry/Palindrome criteria are in `lean/P196/Foundations/LychrelDigitSums.lean`. All exponents below are positive. No fixed cap, fixed lane count, or polynomial mantissa degree is assumed.

## 1. Exact cyclic debt, including factor loss

Write \(R=10^r-1\). Let \(m>0\) be a representative divisible by \(R\), with actual width \(L\), digits \(a_i\) indexed from the units end, and \(q_i=a_i+a_{L-1-i}\). Define \(t_j=\sum_{i\equiv j\bmod r}a_i\), \(j^*=L-1-j\bmod r\), and \(Q_j=\sum_{i\equiv j}q_i=t_j+t_{j^*}\). All subscripts on cyclic words are modulo \(r\).

There is a unique integer cyclic carry word \(c\) with
\[
t_j=10c_j-c_{j-1}.
\]
Indeed, \(c_j=R^{-1}\sum_{k=0}^{r-1}10^k t_{j+1+k}\). Each rotated evaluation is divisible by \(R\) since the initial evaluation is divisible by \(R\) and 10 is a unit modulo \(R\). Every rotation is positive, so \(c_j\ge1\). Put \(e_j=c_j-1\), \(d=\sum_j e_j\). Then
\[
S(m)=9(r+d),\qquad
Q_j=18+10(e_j+e_{j^*})-e_{j-1}-e_{j^*-1}.
\tag{1}
\]
Thus \(d\) is a nonnegative integer, not an arbitrary signed cancellation budget. This is invariant under the choice of signed polynomial expression for \(m\); normalize its digits first. For fixed width, equal-next representatives have exactly the same \(q\) by the repository theorem `ReverseAddInverse.same_width_step_eq_iff_pair_sums`, hence the same \(S\). Across different widths this last conclusion must not be assumed.

Let \(E=\sum_j10^j e_{j^*}\). Evaluating the reflected digit aggregate gives the precise physical residue
\[
10\,\operatorname{step}(m)\equiv99E\pmod R.
\tag{2}
\]
Proof: the reversed aggregate is \(t_{j^*}=10c_{j^*}-c_{j^*-1}\); the second term is the cyclic right shift of the first carry word and its evaluation is \(10^{-1}\) times that of the unshifted word. The constant-one contribution cancels modulo \(R\). If a physical row \(n\) has \(\operatorname{step}(n)=\operatorname{step}(m)\), (2) is its genuine next residue, irrespective of the width of \(n\).

**Sharp persistence restrictions.** If \(d>0\) and the old literal modulus persists, then
- for odd \(r\), \(d\ge r\), with equality only if all \(e_j=1\);
- for even \(r\), \(2d\ge r\), with equality only if \(e\) alternates 0 and 1.

For odd \(r\), \(\gcd(R,99)=9\) so \(R\mid9E\). Its nonnegative cyclic coefficients \(9e_{j^*}\) have total \(9d\). Any nonzero nonnegative cyclic word evaluating to a multiple of \(R\) has total at least \(9r\), by the positive cyclic carry proof above, which does not require coefficients to be individual digits. At equality the coefficients are all 9. For even \(r\), use \(99E\), with cyclic coefficients \(9(e_{j^*}+e_{(j-1)^*})\), total \(18d\); at equality every adjacent pair of \(e\)'s sums to 1. Conversely these equality words and the all-zero debt word do give persistence by (2). Thus small nonzero debt necessarily entails literal factor loss, even though equal-next reembedding may recover it.

## 2. Sharp overflow-palindrome debt barrier (all widths and lane counts)

The original palindrome criterion says that a growing step can produce a palindrome only if every true raw column is 0 or 11 and its exterior column is 11. Consequently every cyclic \(Q_j\) is divisible by 11. Reduce (1) modulo 11:
\[
e_j+e_{j^*}+e_{j-1}+e_{j^*-1}\equiv7\pmod{11}.
\]
The left side is nonnegative, so is at least 7. Summing over the cycle (each of the four index maps is a permutation) gives
\[
\boxed{4d\ge7r.}
\tag{3}
\]
Therefore a same-next representative with \(4d<7r\) and at least one true raw column \(\ge10\) has a nonpalindromic **physical next**. A non-growing palindrome would require all columns \(\le9\); a growing palindrome contradicts (3). No condition on literal factor persistence is used. In particular the carry requirement is automatic if \(L<2(r+d)\), because \(\sum_i q_i=18(r+d)>9L\).

This bound is sharp for unbounded ranks, not merely a small integer example. For any \(r=4k>0\), take \(L=6r\) and the cyclic debt word \(e=(1,2,2,2)^k\), so \(d=7r/4\). The required digit aggregates \(t=(17,28,27,27)^k\) follow from (1)'s carry equation. Reflection is \(j^*=r-1-j\), with no fixed residue. For each pair \(j,j^*\), choose \(p=1+e_j+e_{j^*}\) active out of six lane positions of residue \(j\), and their exact reflected partners; \(p=4\) or 5. Give the active digits of residue \(j\) values in \([2,9]\) totaling \(t_j\) (possible since \(2p\le t_j\le9p\)); reflected digits are 11 minus those digits. Inactive pairs are zero. The partner aggregate is \(11p-t_j=t_{j^*}\). Choose the first \(p\) lane positions for each \(j<r/2\), so the outer pair is active and the actual leading digit is positive. Thus the constructed integer is genuinely divisible by \(R\), has the stated debt, and has true symmetric raw columns 0 or 11 with outer column 11. Its actual next is a palindrome by the original criterion. Example at \(r=4\):
\[
220072209522996209940099 \longmapsto 1210122112222222112210121.
\]
This construction is a sharpness counterexample, not a candidate Lychrel orbit.

## 3. Global clock accounting, even when alias width changes

At physical time \(t\), let \(n_t=\operatorname{orbit}(n_0,t)\) and choose any positive canonical \(m_t\) with \(\operatorname{step}(m_t)=\operatorname{step}(n_t)\). Suppose \(R_{r_t}\mid m_t\), and define \(d_t\) by (1). Let \(C_t\) count the *actual* outgoing carries of addition on \(m_t\), including a possible final carry, and \(B_t\) the corresponding count on \(n_t\). The exact ordinary digit-sum balance gives
\[
S(n_{t+1})=9(2r_t+2d_t-C_t).
\]
For all \(t\), \(S(m_t)-S(n_t)=9A_t\), where \(A_t=(C_t-B_t)/2\) is a signed integer. Indeed equal next implies \(2(S(m_t)-S(n_t))=9(C_t-B_t)\). Same-width reembedding implies \(A_t=0\); cross-width reembedding need not. In particular the general rank-reset ledger is
\[
r_{t+1}+d_{t+1}=2r_t+2d_t-C_t+A_{t+1}.
\tag{4}
\]
Only one physical clock passes, and (4) does not identify two different time horizons. Widths of equal-next positive representatives can differ by at most one since a genuine addition preserves width or gains one.

A global constructive target is now precise: produce a finite \(n_0>0\), representatives with unbounded \(r_t\), exact equal-next, and \(4d_t<7r_t,\ C_t>0\) at every physical time. The first output \(\operatorname{step}(n_0)\) would be a positive Lychrel seed. This follows by applying the safety barrier at each actual time; the representatives are not assumed to be the physical orbit. No such closed family has been obtained.

## 4. Zero-debt rank envelope and first two-lane reset obstruction

For same-width aliases, \(d=0\) is equivalent to the flat aggregate condition \(Q_j=18\) for all residues at \(r=S(n)/9\). Necessity is (1). For sufficiency, choose each reflected pair of digits by splitting its raw sum \(q\) between \(\max(0,q-9)\) and \(\min(9,q)\). For distinct reflected residue classes the aggregate interval is centered at 9 because total raw mass is 18; it contains the integer 9. In a self-reflected residue the aggregate is already 9 (including an even true center if present). The outer split can make the actual leading digit positive: if its \(q\ge10\) this is forced, and if \(1\le q\le9\) its allowable lower bound is strictly below the interval midpoint, allowing a positive leading choice at total 9. Every resulting digit aggregate is 9, hence its value is divisible by \(R\). These choices preserve actual width and raw word.

In a zero-debt row, aggregate the physical outgoing carries by residue, \(b_j=\sum_{i\equiv j} c^{\mathrm{phys}}_{i+1}\). The next actual digit aggregate (including overflow at position \(L\)) is
\[
t'_j=18+b_{j-1}-10b_j\ge0.
\]
At a maximum \(M\) of \(b\), \(9M\le18\). If any \(b_j=2\), its predecessor must also be 2; all entries would then be 2, making all output digits zero, impossible. Thus \(b_j\in\{0,1\}\), \(C\le r\), and \(S(n')=9(2r-C)\). Equation (2) guarantees \(R\mid n'\). If the next row is also zero-debt with a same-width representative, its rank is \(r'=2r-C\), so \(r\le r'\le2r\); equality \(r'=2r\) is exactly the carryless palindrome transition, and every strict subdoubling transition is safe. If \(r'=r\), \(b\) is all ones, the new literal digit aggregate is all 9. Any all-time zero-debt strict-subdoubling orbit has nondecreasing unbounded ranks, using the repository theorem `DecimalUnboundedMass.digitSum_unbounded`.

**High-rank freeze.** If \(L<2r\) and \(Q_j=18\), put \(h=L-r\). The full LSD-first raw word has form \(U\,18^{L-2h}\,\operatorname{rev}(U)\), where \(|U|=h\), \(U_i+U_{h-1-i}=18\). This follows directly from the one- and two-column residue classes. The central 18 block is nonempty and forces carry 1. The right cap is the pointwise complement of the left cap, and the carry rule satisfies \(f(18-q,1-c)=1-f(q,c)\). The two cap carry counts sum to \(h\), the central count is \(L-2h\), hence \(C=L-h=r\). Therefore rank cannot increase in the high-rank phase, and the old literal modulus and minimal mass survive. This includes \(h=0\).

**No safe immediate rank birth at the exact two-lane boundary \(L=2r\).** Now the raw word is \(U\operatorname{rev}(U)\), \(|U|=r\), with the same anti-reflection. Let \(H\) be the carry after the first cap, and \(k\) the number of its trailing 9s, also its leading 9s. If \(H=1\), complementary carries give \(C=r\). If \(H=0\) and all columns are 9, \(C=0\) and the next is a palindrome. Otherwise the second cap starts with carry 0 rather than the complementary carry 1; the mismatch persists through its first \(k\) nines, and is repaired by the first non-nine column. Hence \(C=r-k\), final carry 1, and \(r'=r+k\). A strict increase requires \(k>0\). Write \(b=U_{r-k-1}\le8\) (the last non-nine column leaves carry 0). The genuine next width is \(2r+1\), its units digit is 9 and its leading digit 1, so its outer raw sum is 10. If the next were saturated at rank \(r+k\), the high-rank cap length would be \(h'=r+1-k\), and anti-reflection would force raw column \(h'-1=r-k\) to equal 8. But that column pairs the actual digit 9 from the first cap's trailing nines with actual digit \(b\) from the first non-nine in the second cap; its sum is \(9+b\ge9\). Contradiction.

Thus a zero-debt construction cannot keep renewing while confined to the high-rank/two-lane boundary. It must visit width \(>2r\), or allow positive debt or width-changing alias mass offsets. Rank birth in the wider regime is not excluded: \(70822107\to140944914\) is a literal zero-debt same-width-class rank \(3\to4\) transition (the second row does not itself have the new literal divisor 9999); \(1494504\to5549445\) is rank \(3\to4\) and enters a high-rank phase. Neither is an all-time invariant. This is a global accounting and safety barrier, not an enumeration of cap candidates.

## 5. Reproduction and limitations

The sharpness family is directly reproducible without a search:

```python
for r in (4, 8, 12, 20, 40, 100):
    L = 6*r
    e = [1,2,2,2]*(r//4)
    t = [9+10*e[j]-e[(j-1)%r] for j in range(r)]
    a = [0]*L
    for j in range(r//2):
        p = 1+e[j]+e[r-1-j]
        left = t[j]
        for lane in range(p):
            x = min(9, left-2*(p-1-lane))
            assert 2 <= x <= 9
            i = j+lane*r
            a[i], a[L-1-i] = x, 11-x
            left -= x
        assert left == 0
    n = sum(x*10**i for i,x in enumerate(a))
    out = n+int(str(n)[::-1])
    assert len(str(n)) == L
    assert n%(10**r-1) == 0
    assert sum(a) == 99*r//4
    assert str(out) == str(out)[::-1]
    assert [sum(a[i] for i in range(j,L,r)) for j in range(r)] == t
```

Executed successfully at the six stated ranks in Python. The mathematical proof above supplies the arbitrary-rank argument; the finite run is only a sanity check. The companion Lean source, if present, is a draft of the abstract arithmetic/soundness consumers, not a formalization of the digit-aggregation bridge or the two-lane theorem. No Lean installation is available in this session; do not record this as a kernel-checked result. The direct all-time existence construction remains open. Next substantive target: nonstationary closure of the positive-debt envelope (1),(3),(4) with endogenous rank/alias offsets, not fixed-rank persistence.
