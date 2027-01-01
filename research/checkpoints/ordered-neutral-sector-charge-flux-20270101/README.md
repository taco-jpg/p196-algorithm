# Ordered neutral-sector charge transport and extreme-stock flux
2027-01-01, Serotine researcher 1082. Independent analytical lane; no cap replay. Status: paper proof and independently executed exact-integer regression; Lean 4.19 kernel NOT run. No existence claim. Original decimal reverse-and-add only.

## Definitions, actual width and carry
For positive n of decimal width w, write its little-endian digits d_i, 0<=i<w. Let q_i=d_i+d_{w-1-i}, extended across the entire original row (so at an odd center q_i=2d_i). Define c_0=0, c_{i+1}=floor((q_i+c_i)/10), e_i=q_i+c_i-10c_{i+1}, g=c_w. The actual successor m=n+rev(n) has digits e_0,...,e_{w-1}, and e_w=1 exactly when g=1. Width w'=w+g: when g=0 the top output is positive since the top input q_{w-1}>=1. F means g=0, G means g=1, not a prescribed schedule. The original reversal may have leading zeroes; the padded addition is exact. Set h=floor(w/2), h'=floor(w'/2). Let Q(k)=sum_{i<k}q_i for 0<=k<=h. Q'(j) is the corresponding *actual* outer-pair digit mass in m. In the G shifted formula only, q_k can be the doubled old center when w is odd, k=h.

## Exact prefix formula
The sum of emitted digits on any interval [a,b) is
sum e_i = sum q_i + c_a - c_b - 9 sum_{j=a+1}^b c_j.
Summing the disjoint low and high intervals gives, for 1<=k<=h:
F: Q'(k)=2Q(k)+c_{w-k}-c_k-9(sum_{j=1}^k c_j+sum_{j=w-k+1}^w c_j).
G: Q'(k)=Q(k)+Q(k-1)+c_{w-k+1}-c_k-9(sum_{j=1}^k c_j+sum_{j=w-k+2}^w c_j).
In G the new leading digit 1 cancels c_w=1 in the high interval identity.
For G and 0<=k<=h with k+1<=h':
Q'(k+1)=2Q(k)+q_k+c_{w-k}-c_{k+1}
 -9(sum_{j=1}^{k+1}c_j+sum_{j=w-k+1}^w c_j).
This formula includes the actual extra pair on odd-to-even G; at k=h, w=2h+1, q_k=2d_h and the carry difference vanishes. On even-to-odd G the new unpaired digit is excluded from Q'; handle the true center using total digit mass S(n), not a fictitious pair. S(m)=2S(n)-9 sum_{j=1}^w c_j, including the leading digit when g=1, so S(m)=2S(n) mod 9.

Consequently the three transport errors E modulo 9 are
F, k->k: c_{w-k}-c_k;
G, k->k: -q_{k-1}+c_{w-k+1}-c_k;
G, k->k+1: q_k+c_{w-k}-c_{k+1}.
For a cut moved farther, add the signed sum of the actual target q' columns crossed to E. No assumed clock, artificial center, or wrapping is used. In a homogeneous neutral run, if the relevant carry ports agree and the adjacent crossed q is divisible by 9, E=0. Matched ports at the OLD cut alone do not suffice for G unless the relevant neighboring carry also matches. A neutral cut need not exist on the next row; the result is conditional on its true transport.

## Coalescence potential and exact birth debit
For time t set A_t(k)=2^{-t}Q_t(k) in Z/9 (2 is a unit); append endpoints 0 and 2^{-t}S(n_t)=S(n_0) mod 9. The latter is a virtual endpoint representing total digit mass, not a false central folded pair. Use any ordered finite list of valid cuts, with endpoints treated as separate labels even if their coordinates coincide. Define d_9(a,b)=min(|r|,9-|r|) where r is the least nonnegative representative of a-b; equivalently min_{z in Z}|a-b+9z|. The triangle inequality follows by choosing minimizing integer lifts for the two successive differences, then using ordinary absolute-value subadditivity. Let V be the sum of d_9 along the ordered list.

For arbitrary variable-time contacts, delete a cut a between l and r: V decreases by d_9(l,a)+d_9(a,r)-d_9(l,r)>=0. Inserting a new cut reverses that identity. Thus an arbitrary finite sequence of deletions and insertions inheriting either adjacent normalized charge cannot increase V. A transported cut has normalized error 2^{-(t+1)}E; changing its charge increases V by at most twice the circular distance from 0 of that error, by the triangle inequality on both adjacent edges. Therefore for any finite transport/deletion/insertion history, V_T <= V_0 + 2 sum of normalized transport error magnitudes + sum of nonnegative insertion costs (subtract deletion costs if tracking exact loss, and replace the transport bound by its exact edge changes if desired). This rules out regenerative *charge variation* via pure coalescence, even without a fixed clock cycle. It does not bound physical stock production, does not claim V>0 implies safety, and does not exclude cuts with real charge births or crossing defects. In the #962 synchronized neutral-release situation all four internal charges are zero mod 9, so this potential alone is blind to their stock.

## Exact extreme-stock mass flux (pivot)
Define a folded extreme stock column by q_i in {0,18}, for 0<=i<h. M(n) counts these, H(n) counts 18, Z(n) counts 0. Use actual next folded q'_i=e_i+e_{w+g-1-i}. Compare indices i<h (outer anchored, no artificial center).
For q'_i in {0,18}, both emitted digits must respectively be 0 or both 9. The low emission e_i=(q_i+c_i) mod 10 is 0 or 9 only when q_i belongs to {0,8,9,10,18}, because 0<=q_i<=18 and 0<=c_i<=1. If q_i=0 its low emission is 0 or 1, hence cannot become 18; if q_i=18 its low emission is 8 or 9, hence cannot become 0. Thus a new stock at an old index must come from q_i in {8,9,10}, and a surviving extreme stock cannot flip type at the same index.

Let B count old-index nonstock -> stock, D old-index stock -> nonstock, C=1 if h'=h+1 and the extra true-center pair is extreme, otherwise 0. Exact identity:
M(m)=M(n)+B-D+C.
C is possible only on odd-to-even G. On every G q'_0=e_0+1 is in [1,10], never extreme; thus an extreme head is necessarily lost. Telescoping gives sum B=M(n_T)-M(n_0)+sum D-sum C, with sum C <= h_T-h_0. No purely internal birth from q other than 8,9,10 is possible.

For F write a_i=c_i,b_i=c_{w-1-i}. Exact H births occur at q_i=8 with a_i=b_i=1, or q_i=9 with a_i=b_i=0. H losses occur at q_i=18 unless a_i=b_i=1. Exact Z births occur at q_i=9 with a_i=b_i=1, or q_i=10 with a_i=b_i=0. Z losses occur at q_i=0 unless a_i=b_i=0. These lists follow by solving (q_i+a_i)%10=(q_i+b_i)%10=9 or 0 in the finite ranges. For G, i>=1, the two conditions use (q_i,c_i) and (q_{i-1},c_{w-i}); this includes q_i=2d_i at the true old odd center when it becomes paired. At i=0 the new leading digit is 1, so neither stock type is possible. This is an exact aligned-overlap birth/loss budget at *every actual clock*, not an abstract fixed macro.

## Parametric counterexample to closure by ordered charge and stock alone
For arbitrary integers a,b,c,d>=3 set P=18^a 0^b 18^c 0^d, where powers mean repeated columns. Compare two actual even-width raw folded rows A=[2,3,4,9]P and B=[2,3,9,4]P. Realize each with head pair (1,1), and every subsequent pair split (min(q,9), max(q-9,0)); the high digits are the first split components in outer-to-inner order, low digits the second components reversed. Both are positive, end in 1, are nonpalindromic due to the asymmetric q=9 pair, have equal true width, head, center, raw-value multiset, ordered four stock lengths, and equal exact Q at every cut inside the common P. The four cuts two columns into the four runs have matched ports 11,00,11,00 and charge 0 mod9, since the first four columns have mass18 and P consists entirely of multiples of9.

Both have actual F: q_0=2 forces both final and initial outgoing head carries to zero. Direct exact carry calculation on the first four columns gives A'=[4,6,9,9] and B'=[4,6,18,9]; the common P has identical entire output tail in both cases, since the carry entering P from the outer side is 0 in both and the reverse carry comes from the same tail. In B the q=9 between strict low values has two incoming zero carries; in A the q=9 adjacent to the first 18 has opposed incoming carries. Thus B produces one additional H birth and no additional loss, despite identical summary charges, ordered old stock lengths and clock. This works for arbitrarily large independent a,b,c,d. In particular, no update law depending only on these summaries can compute the exact extreme-stock flux. A sufficient invariant could still use richer information; this is not a nonexistence theorem.

Also neutral matched stocks alone do not separate current palindromes: any even-width palindrome with digits chosen from {0,9} and outside digit9 has only q=0/18, all prefix charges zero and arbitrarily large four-stock patterns. It is an actual F image of a nonpalindromic seed formed by splitting each reflected input sum 9 or 0 into (9,0) or (0,0) respectively. The next clock of the palindrome is genuine G because its outside sum is 18. This does not assert a high-containing predecessor can hit in F; it shows that the stock and charge summary of a row is not itself a safety witness.

## Verification and precise remaining task
Independent Python regression passed 103,000 original integer reverse-and-add steps (n=1..100000 and 3000 deterministic random positive integers of widths1..160), and 500 pairs of the parametric families (independent lengths3..50). The script checks actual digit addition, exact prefix identities, true odd center, stock birth/loss identity, type preservation, F birth/loss formulas and paired family. Tests are supplemental to the algebra, not an all-time proof. No local lean/lake executable was available; no kernel claim. No imported Lean source or existing definitions modified.

Next proof obligation: establish an actual invariant controlling B-D with persistent protected high !=11, including the transport defects and aligned two-sided G births, rather than relying on neutral Q alone. Need a finite seed whose true autonomous orbit replenishes such eligible sites. This checkpoint does not establish that such a closed class exists.