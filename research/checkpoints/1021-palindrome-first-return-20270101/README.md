# Palindrome first-return arithmetic: exact short-return rank and long-return obstruction

2027-01-01, Serotine researcher 1021. Baseline main observed at
`8a1953aea57c58026f74ac08bf29c9c97febef65`.

**Status:** paper proof plus executable exact-integer checks; accompanying Lean 4.19 source is a draft, not kernel verified. No Lychrel seed or terminal palindrome has been established. The first-return problem at arbitrary gaps remains open. No statement here modifies the original integer operation.

## 1. Existing exact criterion and reduction

Write F(n)=n+reverse10(n), using the ordinary decimal representation and dropping reversed leading zeros. Reuse `DecimalDigits.step_palindrome_iff` in `lean/P196/Foundations/LychrelDigitSums.lean`: for a positive canonical source of length L, with symmetric raw pair sums q_i, its next state is a palindrome iff either every q_i <= 9 (no carry) or q_0=11 and every q_i belongs to {0,11} (growth). This is existing mathematics, not a new claim.

If P is a palindrome, its first step is exactly 2P. A first positive return exists at clock 1 iff every digit of P is at most 4. Indeed all q_i=2p_i, so the overflow branch q_0=11 is impossible. In particular a high-digit palindrome (one with a digit >=5) leaves the palindrome set. If a terminal palindrome exists, its immediate successor is a genuine Lychrel seed: the orbit of F(P) at k equals the orbit of P at k+1. More generally a last hit on any genuine positive orbit supplies a finite positive Lychrel tail.

## 2. Exact full-word two-clock map, with both physical width cases

Index P's true digits from the units side, p_0,...,p_(L-1), with p_i=p_(L-1-i) and 1<=p_0<=9. Put
a_i=p_i mod 5, b_i=floor(p_i/5), u_i=2a_i+b_i.
Set b_-1=b_L=0 for the carry boundaries, and u_-1=u_L=0 for the convolution below.

Ordinary doubling has incoming carry b_(i-1) and outgoing carry b_i at position i. This follows because 2p_i is even and lies either in [0,8] or [10,18]; adding an incoming bit cannot change which side of 10 it occupies. Thus the actual low L digits of 2P are y_i=2a_i+b_(i-1), and its leading carry is b_(L-1)=b_0. These formulas include the true center, not a freely chosen center port.

**Case F (no growth on the first clock): p_0<=4.** 2P has length L. By symmetry of p,a,b, its raw pair sums are
r_i=y_i+y_(L-1-i)=4a_i+b_(i-1)+b_(i+1).
At the two outer positions r_0=r_(L-1)=4p_0+b_1 (with b_1=0 if L=1).
Since r_0 belongs to {4,5,8,9,12,13,16,17}, it cannot be 11. The second clock can produce a palindrome only by the no-carry branch, and does so iff every r_i<=9. If so, its actual digits are exactly r_i.

**Case G (growth on the first clock): p_0>=5.** 2P has length L+1, y_L=1, with the same lower digits y_i. The actual reflected partner of y_i is y_(L-i), not y_(L-1-i). For every i=0,...,L the new raw pair sums are
r_i=u_i+u_(i-1).
The boundary r_0=u_0=2p_0-9 belongs to {1,3,5,7,9}. Therefore the second clock cannot be a palindromic growth clock, and F^2(P) is a palindrome iff every r_i<=9. If so, its digits are exactly the convolution r_i. This is a full true-width formula, with the center included. In polynomial notation R(X)=(1+X)U(X), so in this case F^2(P)=11 U(10) when the second step is palindromic. If L is even then U is an even-length palindrome and F^2(P) is divisible by 121.

Consequently for every positive P that is a palindrome, F^2(P) being palindromic forces *no growth on the second clock*, regardless of whether F(P) was itself palindromic. If P has a high digit, the displayed inequalities are necessary and sufficient for first return at exactly clock 2. All formulas concern the actual integer iteration and actual length.

**Fixed-case inverse uniqueness before normalization.** In Case F, the full raw r-word determines a_i=floor(r_i/4) because the neighbor-bit sum is at most 2. It also determines b_(i-1)+b_(i+1)=r_i mod4. Starting with b_-1=b_0=0, reconstruct b_1,b_2,... in order by subtraction. Thus p_i=a_i+5b_i is unique within this case and width. In Case G, r_0=u_0 and r_i-u_(i-1)=u_i, so recover the entire u word; p_i=floor(u_i/2)+5(u_i mod2). These are two-clock, fixed-case injectivity results, not injectivity of the full arbitrary-time return map.

## 3. An arbitrary-chain rank for short palindrome returns

For a palindrome of length >=3 let (A,B) be its leading two digits (also its units and tens digits in that order). Every pair of successive palindromes separated by one or two actual clocks obeys one of the following *necessary* head transitions. All are derived from Section 2 or the one-clock criterion; no independent interior clocks are introduced.

* 1 clock: A<=4, B<=4, (A',B')=(2A,2B).
* 2 clocks, F: A<=2 and B mod5<=2,
  (A',B')=(4A+floor(B/5), 4(B mod5)+e), with e=b_2 in {0,1}.
  This follows because r_0,r_1<=9 and b_0=0. We deliberately allow either bit e, even when the true center would force one; an upper approximation is sufficient for a no-cycle rank.
* 2 clocks, G: A>=5, v=2A-9, w=2(B mod5)+floor(B/5), v+w<=9,
  (A',B')=(v,v+w).

These rules also cover a two-clock edge that skips an intermediate palindrome, so they apply in particular to genuine consecutive hits. The table below is a rank on all 90 possible heads. Columns are B=0,...,9; rows A=1,...,9.

```
4 3 2 2 1 5 4 2 0 0
3 2 2 1 1 2 1 1 0 0
4 2 1 2 1 0 0 0 0 0
2 1 1 1 1 0 0 0 0 0
4 3 6 3 1 3 2 5 1 0
3 1 1 1 0 2 1 1 0 0
4 6 1 0 0 3 2 0 0 0
1 1 0 0 0 1 0 0 0 0
1 0 0 0 0 0 0 0 0 0
```

Each of the three formulas strictly decreases this table entry on its stated domain. The accompanying exact verifier checks all 69 distinct directed edges, as well as a length-six path in the upper approximation. The rank is at most 6, hence any actual chain of consecutive palindromes with gaps <=2 contains at most six such gaps (seven palindrome states). This is a bound on arbitrary chains, not an orbit-prefix search. The table does not prove that the longest abstract path is physically realizable.

The positive integer orbit strictly increases, since reverse10(n)>0 for n>0. Hence an infinite palindrome-hit chain eventually has width >=3. If such a chain existed, it would have infinitely many gaps >=3: otherwise its tail would violate the decreasing rank. This is an unconditional necessary restriction on all infinite palindrome-hit chains, but not an exclusion of such chains.

## 4. Exact obstruction to a naive arbitrary-gap rank

A long first-return edge can preserve all of (leading pair, width parity, residue modulo 99, digit sum). The following is a single exact original orbit:

```
t=0      144594495441
t=1      289188990882
t=2      577288872864
t=3     1045567755639
t=4     10411145411040
t=5     14422599522441
```

Only t=0,5 are palindromes; every equality is ordinary reversal plus addition. At both endpoints the leading pair is (1,4), width parity is even, residue modulo 99 is 0 (so both residues 9 and 11 are 0), units are nonzero, and digit sum is 54. Width grows 12 -> 14. Thus there is a genuine first-return self-edge on this observation quotient. No strictly decreasing rank *solely on that tuple* can handle all actual first returns. This is not a cycle of the actual integers.

Another exact obstruction to extending the particular rank in Section 3 to arbitrary times is
181 -> 362 -> 625 -> 1151 -> 2662.
The first-return gap is 4 and head rank increases 0 -> 1. Neither example is a candidate Lychrel proof.

## 5. Remaining obligation

The short-return rank forces recurrent long excursions if a positive orbit has infinitely many palindrome hits. To prove existence by this route one must bound or eliminate those long excursions for a fixed real finite P, or find a genuinely global resource changed by them. In particular, the first-return observation (head, mod 99, parity, digit sum) is insufficient, even in residue-zero. Neither a short-return theorem nor an isolated self-edge can imply a terminal palindrome.

Verification: `verify.py` checks the finite rank table and exact displayed traces, not the infinite dynamics. `FirstReturnRank.lean.txt` is an uncompiled Lean draft for the rank arithmetic, finite return counterexamples, and last-hit extraction on the original definitions. The paper full-word bridge is separate; no kernel acceptance or complete formalization is asserted. Lean was not installed in the execution environment and the release host could not be resolved. 
