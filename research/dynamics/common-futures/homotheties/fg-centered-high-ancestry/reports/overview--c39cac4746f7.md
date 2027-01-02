# Exact decimal FG trailing-zero homothety and its centered-high predecessor grammar
Inspired by binary35 four-clock family, not a radix substitution proof of decimal existence. All operations below are the ordinary decimal reverse-and-add.

For d>=4,k>=d, P=10^k,D=10^d,a=55·10^(d−2),b=55,s=k+d−2, let H=aP−55=55(10^s−1) and A=P H. The palindrome H is literal digits 54·9^(k+d−4)·45, width k+d. Hence A has k terminal zeros, actual reversal H, and B=f(A)=(P+1)H. Since delta=a−55>0, literal normalization is
B=aP²+(delta−1)P+(P−55),
outer cap a width d and both inner blocks padded k. Reversing low block P−55 gives aP/D−1; reversing cap a gives55. The middle cap delta−1=55·10^(d−2)−56 has digits 54·9^(d−4)·44, whose exact d-digit reversal is44·9^(d−4)·45=D−a−55. Therefore actual whole reversal is
R(B)=(aP/D−1)PD+(D−a−55)P+55
=aP²−(a+55)P+55=(P−1)H.
Consequently f²(A)=2A exactly, true clock F,G (A and B have width2k+d, 2A width2k+d+1). A/2A end zero, B−R(B)=2H>0, all three nonpal. Variable k,d independent in the stated range. This is a two-clock homothety, not a growing-rank recurrence.

For comparison, this is the unique positive-delta shape of the literal pal-core ansatz H=aP−b, with u=a−1 true d-digit, a<D=10^d,b=D−R_d(u), and requirement R((P+1)H)=(P−1)H. If delta<=0, normalized leading a−1 yields reverse constant −b, desired +b, impossible; if delta>0, reverse identities require R_d(a)=b and R_d(delta−1)=D−a−b. First condition says R_d(u)+R_d(u+1)=D. If trailing-nine count of u is r0, reversal difference R_d(u+1)−R_d(u)=11·10^(d−r0−1)−D. Hence R_d(u)=D−55·10^(d−r0−2); integrality requires d−r0−2>=0 and true leading u>0 excludes an extra trailing zero of this reversal, so d−r0−2=0. This gives u=54·9^(d−2),a=55·10^(d−2),b55. d=2 has delta0, d3 fails middle reversal, d>=4 works as proved. Cases with a=D (different true leading width) outside this classification.

## Exact ancestor role of a homothety source
Its folded raw word is
T=[5,4]9^(k−2)[14,13]18^j, j=floor(d/2)−2>=0,
true even for d even, true raw center18 for d odd. This follows literally from H digits and trailing k zeros. A G predecessor has true width one less; denote low carry l, high incoming h, low emitted b_i=(q_i+l_i)%10, high emitted a_i=(q_i+h_(i+1))%10; true G q'_0=1+b0,q'_i=b_i+a_(i−1), with odd→even final pair=(c_raw+l_m)%10+a_last and even→odd center=2a_last. Head T0=5 forces strict G source q0=14, and target q1=4 implies source h1=0, b1=0, source q1=9 (l1=1), h2=0. Repeating through target ordinary9 stock forces source [14]9^(k−1). Target next14 gives b_k=5, source q_k=4, low in1/high out0, hence low out0. At target next13 the two branches are high-out-from-following h_(k+1)=0 forcing source next9 (low0/high0) or h_(k+1)=1 forcing source next18 (low0/high1, then low1). Through remaining target18 each branch forces its uniform matched stock: 9 with matched00 or18 with matched11. The true center resolves parity:
* even T (d=2j+4): source odd [14]9^(k−1)[4]18^j, center18. For j=0, final output13 requires c_raw18; for j>=1, uniform9 matched00 branch would require odd source center raw digit9 to emit final low9, impossible since true raw center even. Matched18 branch central low1 and c_raw18 emits9, works.
* odd T (d=2j+5,c_raw18): source even [14]9^(k−1)[4]9^(j+1) matched00 OR [14]9^(k−1)[4]18^(j+1) matched11. Strict true terminal even cut l=h gives last emitted high9 in both, correct raw center18.

An explicit alternative F predecessor is [2,12]9^(k−2)[6,16]18^j, same true parity and raw center (18 if odd): true head2 with inward high1 gives5, next12 low0/high-in0 gives4, Opp10 nine stock remains9, q6 with l1,inward high1 outputs14 and q16 with low0,inward high1 outputs13; matched18 tail and true center preserved. These are actual physical predecessors of the same folded target, not assertions that they occur in the original homothety orbit. Choosing any literal digit realization of each predecessor gives exact samefold target after one clock, hence identical next original numeric future.

## Remaining recurrence gap
2A begins1, ends0 (raw head1), while every A in this family begins5 ends0 (raw head5); both take F, so no immediate same-next reembedding to a different-width or same-width homothety source. For a literal minus-factor disjoint/retained branch n=(10^s−1)U, whenever exact borrow interval length s is maintained, the next quotient U'≡2 mod9 by signed reversal formula U−RU+11·10^h, whereas a homothety quotient 55·10^k≡1. Thus literal retained-rank return requires loss/reembedding; this is not an obstruction to samefold rank aliases. At rank multiple ms, old quotient of a new homothety would be≡m mod9, so m≡2 (rank doubling residue-compatible), but existence of such actual return is not proved.

2A=110P(10^s−1). For d4 this has the shifted factor geometry with Q'=10P and rank exponent of 10Q'−1 (see pal-quotient-plus-overlap-and-shifted-terminal-variant); for d5 old a10 geometry factor100Q'−1 and coefficient11Q'. These are already known finite sequences, not new recurrence. No further offset or horizon scan. Independently check representative original literal paths and the actual predecessor profiles below.


Independent root literal replay: PASS, eight homothety paths and nineteen predecessor cases. Exact reviewed packet `3d47598c57b0bde8b327de4b30aa20a6225e17c8`.
