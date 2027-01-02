# Forced one-block-gap inter-run contact

This is a finite contact identity, not a renewal.

Use the \(K_\ell\) rows of the adjacent README, now with an arbitrary palindromic list of run lengths \(\ell_i\ge6\), indexed in low-to-high order, and exactly one base-10000 zero block between every two runs. Set \(s_i=4\ell_i+4\), \(S_0=0\), \(S_{i+1}=S_i+s_i\). The initial post-contact number is the sum of the isolated \(K_{\ell_i}\) blocks at decimal starts \(S_i\).

Independent block reversal is exact through the clock from row 7 to row 8: rows 0–7 have length at most \(s_i\), and the palindromic run layout with a common width offset aligns their reversed blocks. Let \(C_i\) be the isolated row 8, of width \(s_i+1\), with leading digit 1 and ending in 49. Write \(C_i=10^{s_i}+L_i\), \(0\le L_i<10^{s_i}\). The true overlapped row is \(N=\sum C_i10^{S_i}\). The leading 1 of each lower block contributes one to the units of the next block. Hence the normalized spans are \(L_0\) at the lowest block and \(L_i+1\) at every higher block, with one extra leading 1 at the very highest end. Each increment changes final 49 to 50 without further carry.

Let \(R_{s_i}\) denote the padded reversal on \(s_i\) digits. Since the span list is palindromic, whole-number reversal at its true width gives
\[
\operatorname{rev}(N)=1+10\sum_i R_{s_i}(L_i+\mathbf1_{i<\mathrm{last}})10^{S_i}.
\]
In contrast the sum of independent reversals has \(10R_{s_i}(L_i)+1\) in each block. Since the ending 49 becomes 50,
\[
10(R_{s_i}(L_i+1)-R_{s_i}(L_i))=-89\cdot10^{s_i-1}.
\]
Combining with the single global extra 1 instead of one per span proves
\[
f(N)=\sum_i K_{\ell_i}^{(9)}10^{S_i}-99\sum_{i\ge1}10^{S_i-1}.
\]
Here \(K_\ell^{(9)}\) is row 9 of the exact RLE table in README. Assigning the correction term at \(S_i-1\) to the preceding lower block subtracts \(99\cdot10^{s_{i-1}-1}\). Its row-9 high prefix 104774967 becomes 5774967, reducing its width exactly to \(s_{i-1}\). The highest block retains prefix 104774967 and width \(s_{\rm last}+2\). All blocks retain their long zero interior and low suffix 087936750.

This is an exact absorption of the first overlap, not the earlier isolated-block evolution. The final row has leading digit 1 and units zero and is nonpalindromic. The previous disjoint rows are safe because the top/low corresponding blocks are nonpalindromic (they have the same length and run parameter); the overlap source itself has leading digit 1 and units 9. No periodic stock, original mask role, or rank-increasing loop is restored. The checker verifies the identities in selected literal palindromic run lists; no general all-time safety is claimed.
