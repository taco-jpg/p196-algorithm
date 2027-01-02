# Actual anti-mask rank doubling

Finite safe factor acquisition only. No repeatable connected-component return or Lychrel existence theorem is established.

Let \(s\ge3\), \(S=10^s\), \(M_s=S-1\). The fixed binary base-\(S\) mask (units first) is
\[
b=(0,1,(1,0)^7,0,1),
\]
of length 18. Write \(B=\sum_{i=0}^{17}b_iS^i\) and \(B^*=\sum b_{17-i}S^i\); \(B+B^*=1+S+\cdots+S^{17}\). The actual positive seed \(n_0=11M_s B\) has these six original rows:
\[
n_i=11M_s A_i,\qquad
(A_0,\ldots,A_5)=(B,\ B+9B^*,\ 2B+8B^*,\ 4B+6B^*,\ 8B+2B^*,\ 6B+4B^*+10S^{17}).
\]

**Original reversal and true width.** For amplitude tape \(A\) with coefficients 0..9 and nonzero leading amplitude, write the signed jumps \(x_i=11(A_{i-1}-A_i)_+\), \(y_i=11(A_i-A_{i-1})_+\), with the two outside amplitudes 0. The two-digit amplitudes are zero or a multiple \(11,22,\ldots,99\); \(u_0=0\), \(u_{i+1}=[x_i<y_i+u_i]\). The normalized \(s\)-digit block is \(x_i-y_i-u_i+Su_{i+1}\). The top jump is positive, with exactly two digits after the final subtraction. Ordinary physical reversal has the balance
\[
\operatorname{rev}(11M_s A)=11M_s(-A^*+10U^*),
\qquad U_i=u_{i+1}\quad(0\le i\le17).
\]
This is the actual signed-block oracle, not padded reversal at an artificial longer width. The five outgoing borrow tapes are \(B,B^*,B^*,B^*,B+1_{i=0}\): high amplitude enters/stays with borrow one, low amplitude with zero, except for the first low singleton in \(A_4\). The reflected extra singleton is exactly the last \(10S^{17}\) in \(A_5\). The original step yields the five displayed updates. The first five actual widths are \(18s+2\); the last width is \(18s+3\). Thus the physical calendar is FFFF G. All six original rows are nonpalindromic: \(n_{i+1}\ne2n_i\) for all five clocks, and \(n_5\) has leading digit 1 and units 6. Both width and nonpalindromicity are proved in Lean.

**Genuine new factor.** Group amplitudes modulo \(S+1\), using the even/odd coefficient totals. For \(11A_0,\ldots,11A_4\), the alternating evaluations at \(-1\) are \(55,-440,-330,-110,330\), none divisible by \(S+1\) when \(S\ge1000\). Hence \(M_{2s}=(S-1)(S+1)\nmid n_i\) for \(i<5\). For \(A_5\), division by \(S+1\) gives the signed integer coefficient tape
\[
Q=(4,2,4,0,6,-2,8,-4,10,-6,12,-8,14,-10,16,-12,16)
\]
(units first). Thus \(n_5=11M_{2s}Q(S)\) exactly. This is a genuine rank doubling \(s\mapsto2s\) of an actual nonuniform six-row finite safe segment. It can also be viewed as a base-\(10^r\) binary anti-mask with each bit replaced by a run of length \(p\): take \(s=rp\) and cancel its geometric repunit. The signed coefficient tape's entries are not all nonnegative; the signed balance is exact.

The Lean source imports the verified original-decimal SignedBlockOracle and LeadingWitness, proves the general guarded step adapter and instantiates it on a finite local tape of 18 amplitudes. The finite check is only for the block labels, not a bound on the radix or width. The endpoint full_actual_rank_doubling proves all five original steps, safety of all six rows, and exact old/new factor distinctions. width0 through width4 and wide_bounds prove physical widths. Literal checker samples 14 radix exponents, 70 clocks, 84 safe states (sanity only, including one \(s=2\) case outside the stated Lean bound).

There is no proved way to restart a family member at the larger rank: with \(2s\) block size the quotient has only about nine blocks, while the initial family requires eighteen, and the first raw prefix of \(n_5\) differs. No claim of iteration or actual infinite component is made.
