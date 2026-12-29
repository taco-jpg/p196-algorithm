# Canonical164 two-parent source review

Status: SOURCE_ONLY_UNCOMPILED. This is the author's review, not independent review or native verification.

## Public contracts

1. Earlier000OneSixFourActual196.actual196_one_six_four_two_predecessors has nine explicit inputs: t,L,p,ht,hp,hL,h0,h1,h2. The only occurrence is the supplied canonical p at orbit196(t), with t>=2, width>=3, prefix[1,6,4].
2. Its witnesses d,K and e,J represent orbit196(t-1) and orbit196(t-2), respectively. They are not arbitrary rows selected solely by their prefixes.
3. The witnesses satisfy L=K+1 and K=J. Both predecessor widths are at least3, obtained from the accepted numeric196_width_bounds lower bound.
4. The q-to-p map ranges over every i<L. The s-to-q map ranges over every i<K. The two-step iterPairs map ranges over every i<L and retains its exact width equality.
5. Neither proof equates infinite coefficient-function tails outside active width.
6. The first physical conclusion is preserved in full: terminal carry1; next width K+1; q prefix[10,14,9]; low carries at1,2,3 all1; reflected carries at K-1,K-2,K-3 equal1,0,0.
7. The second physical conclusion is preserved in full: terminal carry0; next width J; s prefix[5,7,4]; low carries at1,2,3 all0; reflected carries at J-1,J-2,J-3 equal0,0,1.
8. The growing predecessor of output[1,6,4] and nongrowing predecessor of output[10,14,9] are obtained by the exact selected physical theorems. The core does not rederive their scalar cases.
9. The native core depends only on the two new inverse providers and their existing PrefixObstruction/Foundation dependency chain. It does not import the pending canonical000 provider.
10. Earlier000TenNineActualPredecessors.actual196000_ten_nine_with_predecessors has fifteen explicit inputs, in the same order as the old canonical000 theorem. Only T>=7 is strengthened to T>=8, supplying two actual predecessors.
11. The wrapper's first conjunct is the entire old canonical000 result: whole original second-column data, full third-column physical result, resolved two-branch profile and five G2 candidates. None is projected away.
12. The wrapper obtains u1=6 and u2=4 directly from that old result, applies the full9 core to the SAME p at T-6, then rewrites the predecessor clocks to T-7 and T-8.
13. Both imported audits reproduce complete conclusions literally. The author's first comparator invocation passed8/8 groups. This checks source identity, API retention and specified structure only; it is not a Lean type check.
14. Each module has four private scalar arithmetic helpers. The core's maximum private helper Nat arity is2; the wrapper's is1. Neither public proof invokes omega, decide or simp_all.
15. No sorry, admit, custom axiom, native_decide, unsafe declaration or modified provider body occurs in the four selected new sources.

## Mathematical construction

Apply numeric196_width_bounds at t-1 and t-2 to obtain canonical predecessor numerals d and e. The lower inequalities imply that their widths K and J are at least3. Applying representation_next to d and canonical_columns_agree against the supplied p gives the complete active q-to-p map. The physical164 inverse then determines every q prefix coefficient and stated carry.

Apply representation_next to e and compare its output to the SAME d. The determined q prefix lets the physical10149 inverse identify the s prefix and all stated carries. Comparing the widths of these representations yields L=K+1 and K=J. Finally, iterPairs_representation from e for exactly two steps, followed by canonical_columns_agree against p, supplies the complete two-step map without an assumption about tails.

For the000 wrapper, the existing full15 theorem supplies u1=6 and u2=4 for p at T-6. Since T>=8, this age is at least2. The new core therefore supplies the two canonical predecessors, with clocks simplified to T-7 and T-8. Pairing its entire result with the untouched old result yields the advertised conjunction.

## Verification boundary

Native Lean compile invocations:0. Kernel replay invocations:0. Imported audit compile invocations:0. The execution environment is unavailable. The source pair cannot be treated as established until the selected providers, both modules and both imported audits compile with an admissible axiom audit. No conclusion about P196 itself is claimed.
