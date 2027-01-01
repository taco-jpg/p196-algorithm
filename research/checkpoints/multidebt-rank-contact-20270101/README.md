# Multiple antisymmetric debt reembedding and high-rank contact (agent 1119, 2027-01-01)

Status: analytic draft, independently checked with exact decimal integers; NOT Lean-compiled, NOT an existence proof. Original T(n)=n+reverse(n). All digits and polynomial coefficients below are low-first. G means a true width gain and F means no gain.

## Exact fixed-width fiber and multiple-marker normal form

For a width L positive numeral, q_i=d_i+d_{L-1-i}. T(n)=sum q_i 10^i, including when n ends in zero. Two same-width numerals have identical T iff their q words agree. Proof of necessity: subtract two q words, obtaining a symmetric delta with |delta_i|<=18, sum delta_i 10^i=0. Integer carries delta_i=10 c_i-c_{i-1}, c_{-1}=c_{L-1}=0, have |c_i|<=1 by induction. Reflection implies 10(c_i-c_j)=c_{i-1}-c_{j-1}, j=L-1-i; hence c_i=c_j and c_{i-1}=c_{j-1}. These imply period two with both initial carries zero (c_0=c_{L-1}=0, c_1=c_{L-2}=c_{-1}=0). Thus delta=0. The L=1 case is immediate. In particular same-next digit debt is exactly antisymmetric, vanishes at odd center, and must preserve each true digit and nonzero leading digit.

Let A(z) have coefficients in {-1,0,1}, padded to degree L-3, and A*(z)=z^(L-3)A(1/z), L>=3. For integer debt D=99 A(10), the unique possible antisymmetric digit-difference polynomial with coefficients in [-9,9] is
  E(z)=z^2 A*(z)-A(z)+10z(A(z)-A*(z)).
It exists exactly when all coefficients of E are in [-9,9]. For a specified virtual numeral v additionally require 0<=d_i(v)+E_i<=9 and d_{L-1}(v)+E_{L-1}>=1. Then n=v+D has same true width and T(n)=T(v).

Proof: put P=(z^2-1)A. If E is an admissible anti expansion of P(10), P-E=(10-z)C, where c_i in {-1,0,1}, c_{-1}=c_{L-1}=0, because |P_i-E_i|<=11. Summing mirrored coefficients yields 10(c_i+c_j)=P_i+P_j+c_{i-1}+c_{j-1}; RHS magnitude<=6, so C is antisymmetric in width L. In particular c_0=0. Write C=zB. Reflect P-E and add: (z^2-1)(A-A*)=(1-z^2)B, hence B=A*-A. Substitution gives the displayed E. Conversely E is antisymmetric and E(10)=99 A(10) directly, so digit validity suffices. Uniqueness also follows from the first lemma (or applying the same symmetric-carry argument to anti differences). This calculation handles overlapping signed marker debts without independent carry assumptions.

Corollary: if the union of the support of A and A* has no adjacent positions, a mismatch A_i-A*_i!=0 forces |E_{i+1}|>=10, so A=A* is necessary. Nonreciprocal isolated debts cannot be hidden by carries. Adjacent coordinated markers can work: A=-1-z padded in L=5 yields E=(1,-9,0,9,-1); v=20490, n=19401 have T=29892. Arbitrarily many allowed corrections can be superposed via the exact E formula, subject to digit headroom.

## Complete high-rank alias criterion (r>L/2), arbitrary cap

Call C(r,s) the folded class q = a || 18^(r-s) || reverse(a), where L=r+s, 1<=s<=r, a_0>0, a_i+a_{s-1-i}=18. For strict s<r this is exactly existence of a same-width same-next representative divisible by 10^r-1.

Indeed split representative v into high block H of s digits and low r-digit padded block. Their sum is a positive multiple of 10^r-1 and less than twice this modulus; hence the low block is digitwise 9-complement of H padded to r. Then a_i=9-h_i+h_{s-1-i}. Conversely these equations can be solved independently for each reflected h pair with digits 0..9 and h_{s-1}>0 (for s=1 take h_0=1). At contact s=r use the balanced two-block class, excluding the additional all-nine literal multiple. The last cap entry a_{s-1}=18-a_0<18, so s is exactly the boundary of the maximal central 18-run. Hence the strict high rank, if present, is unique. Every digit in the central run is forced to 9 for ALL representatives, ruling out any nonzero antisymmetric debt there.

## Dynamics: rank preserved until true contact; no immediate postcontact strict rank

Take low-to-high carries aCarry_i=A_i, and reflected high-side carries B_i, with A_0=0, B_s=1 while the central 18-run is nonempty. Write f(x,c)=[x+c>=10]. Then A_{i+1}=f(a_i,A_i), B_i=f(a_i,B_{i+1}); complement symmetry gives A_i=1-B_{s-i}. F iff B_0=0, equivalently A_s=1. Under F, new cap entry is 2a_i+A_i+B_{i+1}-10(A_{i+1}+B_i); cap reflection sums remain 18 and central digits all remain 9. Under G, A_s=0, the first central digit becomes 8. New width is L+1, new cap length s+1, same rank r, central 18-run decreases by one. End cap entries are a_0-10 A_1+1 and 9+a_{s-1}-10 B_{s-1}; sum 18. Interior new entries at i are a_i+a_{i-1}+A_i+B_i-10(A_{i+1}+B_{i-1}), which pair to 18 by complement symmetry. Thus C(r,s) -> C(r,s+G) for every precontact step.

At contact s=r, if cap all 9 then T is the all-nine palindrome. Otherwise A_r is determined by last non-9 in cap and B_0 by first non-9; these complement. For F, A_r=B_r=1, same F argument. For G, A_r=B_r=0. If a_0>9, last cap a_{r-1}<9 and the true new center digit is a_{r-1}<=8, excluding a strict high-rank alias. If a_0=9, let k>=1 be the common prefix/suffix length of 9 in the cap. First non-9 is 9+d (1<=d<=9), last is 9-d. New outer raw sum is 10. New central 18-run begins at position r-k+1: the boundary entry at r-k is 18-d (both incoming carries zero there), and all later entries through center are 18. A strict high rank would therefore require outer pair sum 10+(18-d)=18, impossible. If a_0<9 no G. Thus no strict high-rank alias immediately after G at balanced contact. This covers arbitrary cap and true center, not a rank grid.

## Genuine two-clock rank gain beyond the barrier, including literal factor loss

For every integer r>=3, take actual finite v=(10^r-1)(5*10^(r-1)+1), folded contact cap (14,9^(r-2),4). Write y=T(v), z=T(y). Direct canonical carries give low-first digits
 y=(4,0^(r-2),5,4,9^(r-2),4,1),
 z=(5,4,9^(r-3),4,9,4,0^(r-3),5,5).
First step is G, second F. Folded y=(5,4,9^(r-3),14,8,14,9^(r-3),4,5), and folded z=(10,9^(r-2),8,18,8,9^(r-2),10), hence C(r+1,r). For r>=4 set w=z+5(10^(r+2)-10^(r-2)); for r=3 set w=z. The two changed digits are 0->5 and 9->4 in mirrored positions; the leading digit is unchanged. Thus T(w)=T(z), and high/low (r+1)-block digit sums are exactly 9, so (10^(r+1)-1)|w. In fact z mod (10^(r+1)-1)=5(10^(r-2)-10), strictly positive for r>=4. This is genuine rank gain through nonliteral coalescence across a two-clock G F contact.

All of v,y,z,T(z) are nonpalindromes by explicit unequal reflected digits. The next G gives contact C(r+1,r+1) with cap (1,0,9^(r-3),18,17). It is NOT the original cap family. The next four F clocks produce cap (16,15,9^(r-3),3,2), then another G. No renewal or infinite safety proved. Further work must close a variable cap return or allow lower-rank multi-block aliases after contact; neither a one-clock strict high-rank renewal nor independent isolated offcenter marker corrections can succeed.

## Independent exact-integer checks

Python decimal checks (not proof of unbounded statements, not Lean evidence): 10,419 precontact F, 11,674 precontact G, 64,775 nonterminal contact F, 72,396 contact G cases for ranks <=8, enumerating every complementary cap. Debt normal form compared to every bounded anti expansion for widths 3..7: 363 A words, 93 valid including 42 nonreciprocal. Explicit two-clock formula checked for all r=3..101 including the actual factor-loss residue and next contact. No sorry/admit/native_decide, no changes to original definitions. Lean toolchain absent in this execution environment; repository reads for issue/PR 965 and root lean-toolchain returned 404. No Lean acceptance claimed.
