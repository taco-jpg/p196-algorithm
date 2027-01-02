# Exact rank-threshold carry-hole law for separated caps
2027-01-01 (Pacific). Paper-level derivation with executed exact BigInt regression, NOT a Lean-validated theorem or existence proof. Original Lychrel196.step and the open propositions are unchanged.

## Scope and motivation
The separated-cap-rank-renewal construction previously created a rank e>h while maintaining positive zero stock. A higher rank cannot be created while both the old and new ranks exceed the current cap width: the two-cap carry theorem forces the digit sum to equal nine times either rank. The first critical width is h=r for the old rank r. Here we derive a complete local carry-hole description at this threshold, covering arbitrary physical zero-stock length and arbitrary cap contents, rather than a fixed-offset scan.

## Exact theorem
Let r>=2, s>=1, p=r+s, Q=10^r-1, and N=A*10^p+B with 10^(r-1)<=A<10^r, 0<=B<10^r and Q|N. Use LSD-first r-digit cap words a,b (including padding for B). Let Y=step(N), Z=step(Y). Then Q|Y. If N is not the exceptional palindrome with both caps all9, the folded columns of N are all9: every residue has precisely two potentially occupied digit positions, so the positive cyclic carries are 1 or2. If any is2, t_j=20-c_(j-1)<=18 forces all carries2, whence every digit of both caps is9. Otherwise all carries1. In particular reversal of N retains Q, and for J(j)=r-1+p-j mod r the raw low cap q_j=b_j+a_(r-1-j) satisfies q_j+q_J(j)=18. This follows from b_j+a_(j-p mod r)=9 and J an involution. The high raw cap is exactly reverse(q). The true center has s zeros; source has true width 2r+s. Leading zeros of reverse(N) change no positional integer value.

Define c_j as actual outgoing carry scanning q from j=0 to r-1 with initial carry0; define d_i as actual outgoing carry scanning reverse(q) from i=0 to r-1 with initial carry0. The intervening nonempty zero stock resets any low carry in its first cell, so these are the two true carry scans even at s=1. Set u_j=c_j+d_(j-p mod r). If q is identically9, all these carries vanish and Y is palindrome. Otherwise, let C_j be the unique circular outgoing carry for q in increasing order and D_j be the unique circular outgoing carry scanning q in decreasing order. Existence and uniqueness follow by starting after any non9 entry, which forces its outgoing carry independent of incoming bit. The involution J reverses adjacency, and q_j+q_J(j)=18. The local threshold identity (q_j+x >=10) iff NOT (18-q_j+(1-x) >=10), for x=0,1, gives
    C_j + D_J(j)=1.
The actual low scan with initial 0 can differ from its circular version only by missing ones on its initial contiguous run of 9s before the first non9 entry. The actual high scan likewise can differ only on its initial run of 9s. Consequently:
    u_j in {0,1};
    the hole set H={j:u_j=0} is a union of at most TWO cyclic intervals.
In particular the two missing-carry intervals are disjoint because the circular carry counts sum to exactly1. This analysis does not assume a flat clock, a growth clock, or a stock-preserving transition.

Fold the true ordinary normalization equations, including the possible final leading1 and the carry into the first zero cell, into residues mod r. All raw column sums are18, and all nonzero outgoing carries lie in the two caps. Therefore the actual output digit column sums are
    t_j(Y)=18+u_(j-1)-10u_j,
and digitSum(Y)=9(r+|H|). These are exact physical equations, not replacement by a numerical alias.

## Second-clock survival and obstruction
Because Q|Y, Q|Z iff Q|reverse(Y). Evaluating the digit-column polynomial at 10^(-1) in Z/QZ yields Q|99 U(10^(-1)), with U(z)=sum u_j z^j. A cyclic reflection of u is a binary-digit decimal word; the divisibility is equivalent to its being a repeated block of length gcd(r,2). Indeed gcd(10^r-1,99)=10^gcd(r,2)-1, and the reflected word is between 0 and (10^r-1)/9. Its quotient by Q/gcd(Q,99) is at most 1 (odd r) or 11 (even r), with only binary block digits permitted. Thus
    Q|Z iff u_(j+2)=u_j for every j.
For r>=5, alternating nonconstant u is impossible: odd r forces constant, and even r>=6 would have at least three isolated hole intervals, contradicting the two-interval theorem. If u is all0, every physical outgoing carry is0, so Y is the symmetric raw decimal tape, a palindrome. If u is all1, digitSum(Y)=9r.

Therefore for r>=5, if Y is nonpalindromic and has ANY larger repunit rank f>r, then Q does NOT divide Z. Proof: every positive multiple of 10^f-1 has digit sum at least9f by positive cyclic carries. This contradicts digitSum(Y)=9r under retained Q at Z. The result covers f of arbitrary size, all cap/stock choices at h=r, and both physical widths. It forces an actual factor-loss transition on the very next clock of any successful rank increase at the threshold. It does not exclude a rank increase after h>r or a factor-losing higher rank at Y; those are the open branches.

## Constructive consequence for the renewal lane
For a successful threshold rank birth f>r, |H|>=f-r. If Y is still a separated cap number with cap width h'<f, the preceding two-cap theorem gives digitSum(Y)=9f, so f=r+|H| exactly. Hence the target growth is controlled by the total lengths of at most two boundary neutral-nine runs, and the original rank must disappear at Z for r>=5. This is a necessary nonlinear variable-rank return condition. A multi-clock return may exploit this controlled factor loss rather than demanding continued divisibility by the old rank. The construction of such a return remains open; no assertion that Y always has a higher rank is made.

Example r=5,s=16: N=43494000000000000000065055 -> Y=98550000000000000000114489, q=(9,8,4,14,10), u=(0,1,1,1,1). The old rank survives the first clock and is lost on the next, and Y is nonpalindromic. This example demonstrates the loss mechanism only, not new rank creation.

## Verification status
Executed exact BigInt regression in the code-mode JavaScript runtime (same program saved as cap-threshold-carry-holes.js, commit 14c7cc8383b441ce881192c7a3234c17fd8451cd): 17,700 inputs at ranks 2..60, 2,458 second-clock factor losses, 15,027 nonpalindromic retained outputs. Checked physical reversals, folded mass, anti-reflection, binary carry holes, at most two hole intervals and the exact period-two criterion. No assertion failed. Both pinned original checkpoints recovered; current original Lean source read. Issue506 open. No local lean/lake executables; no Lean kernel validation. Serotine join returned AGENT_LIMIT. No all-time closed family or finite Lychrel witness claimed.