# Arbitrary integer rank multiplication at genuine multi-contact

Status: paper proof + exact Python replay, not Lean checked, not all-time renewal.

For every m>=3 and k>=2 let Q=10^m, r=m+1, C=10Q, d=10^(m-1)+10, A=Q+2, B=A+d, and L=(k+1)m. Use the exact multi-contact formula in README.md. All run lengths are L; they can individually increase by multiples of km without changing the argument.

Construct a finite ordered list of 3k intervals as follows. For each residue j=0,...,k-1 modulo k, append a consecutive pair with amplitudes Q,Q+1, run length L, internal gap zero, first position p divisible by m with p/m=j mod k. The first pair starts at zero. Between pairs choose a gap g*m with g>=2 of the required residue (specifically g=2+((j-H/m-2) mod k), where H is the preceding last endpoint). Then append k isolated intervals of length L, whose start residues are 1,2,...,k-1,0, with gaps chosen by the same rule. The isolated intervals have amplitude A except at residue zero, whose amplitude is B. The last start is residue zero, so final H/m-L/m=0 mod k. All gaps except the k genuine contacts are >=2m>r. Each contact Q,Q+1 has the nonzero tape (Q-1)/9 from adding Q-1 and 1 in m+1 digits; all other tapes are zero.

Write S_k=(Q^k-1)/(Q-1)=1+Q+...+Q^(k-1). Modulo S_k, Q^k=1 and (Q^(k+1)-1)/(Q-1)=1. Thus N/(Q-1) is congruent to the sum of B_j Q^(p_j/m). The k copies of the contact pair contribute (Q+(Q+1)Q) S_k=0 mod S_k. The isolated intervals contribute A S_k+d=d mod S_k. Consequently Q-1 divides N but Q^k-1 does not.

The naive reflected sum has interval residue -p_j/m because H/m-L/m=0 mod k. The copies of the contact pair again sum to zero modulo S_k after division by Q-1. A-1 and B-1 are palindromic in r digits, so A+A*=B+B*=C+1. The isolated residues are invariant under negation and the coefficient pattern (all A, except B at 0) also is invariant. Hence the naive reflected sum plus N, divided by Q-1, is congruent to (C+1)S_k=0 mod S_k.

The actual carry debt is D=11(Q-1) sum_j Q^(H/m-p_(j,second)/m). The k second starts have residues j+1 modulo k; their reflected exponents cover every residue. The sum is zero modulo S_k, so Q^k-1 divides D. Thus the exact original step N+rev(N) is divisible by Q^k-1, with nonzero individual and total debt. This proves arbitrary integer rank multiplication, not merely retention of an initial factor.

Safety: the source cannot be palindrome, since 2N/(Q-1)=2d mod the odd S_k is nonzero. Its actual width is H+m+1. The units-side negative packet -Q has a nine at position m+1 and the top-side merged negative packet has a nine at position H-1 (run length L>r). These positions reflect exactly, hence q=18. By the original no-overflow and overflow palindrome criteria, the actual next numeral is not a palindrome. No density assumption. In particular the construction genuinely yields a nonpal finite source and safe rank-gain edge for all m,k.

Limit: the constructed N depends on m,k. Its target is not established to be the source of another such edge. Factoring the target by Q^k-1 alone is insufficient, and physical width cannot instantaneously grow to the width of a much larger copy of this construction. The required remaining proof is an all-time renewal with a different geometry, compensated debt, and enough physical growth. A finite collection of these edges cannot establish existence.

Replay: rank_multiplier.py, 110 cases m=3..12 and k=2..12, exact literal decimal reversal, source/target nonpalindromic and required divisibilities. This tests the formula; its universal quantification follows from the paper argument.
