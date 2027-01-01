# Co-Büchi nonlinear digit-histogram rank obstruction (2026-12-31 Pacific)

**Status: exact paper proof and independently replayable finite witnesses; NOT a decimal Lychrel existence proof.** Original canonical decimal reversal and addition throughout. No Lean compilation is claimed.

## 1. Three genuinely invariant domains

Let T(n)=n+rev(n) for n>0; reversal drops leading zeros in the reversed word (equivalently, uses the original width with zero padding). Let L(n) be canonical decimal width, H(n) the vector of the ten digit multiplicities, B(n) the palindrome flag. For g in {1,3,9}, define D_g={n>0 : 11 divides n and gcd(n,9)=g}. Each D_g is forward invariant: rev(n) ≡ n (mod 9), so gcd(T(n),9)=gcd(2n,9)=gcd(n,9); and rev(n) ≡ (-1)^(L(n)-1)n (mod 11). Positivity is immediate.

Let A(n)=(L(n),H(n),n mod 99,B(n)). A proposed rank can be *any* function of this tuple into a well-founded strict order (including nonlinear natural-valued functions and finite lexicographic tuples), with weak nonincrease at every true step and strict decrease at every departure from B. It cannot exist on any of the three whole D_g. This is not a linear-programming obstruction.

## 2. Exact cycles

Each row below is a genuine integer transition n -> T(n). The target has the identical summary A as the next row's source, cyclically; different underlying integers need not be equal.

g=9:
  15666651 -> 31333302
  31333302 -> 51666615

g=3:
  1551 -> 3102
  3102 -> 5115

g=1:
  179971 -> 359942
  399542 -> 645535
  564553 -> 920018
  802901 -> 912109
  299101 -> 401093
  931040 -> 971179

The first source in each cycle is a palindrome; each last target is also a palindrome and has the same full histogram, width, and residue as the first source. In the unit cycle the residues mod 99 are 88 -> 77 -> 55 -> 11 -> 22 -> 44 -> 88. All intermediate joins match the palindrome flag, including nonpalindromic joins. The first two cycles are actual two-step trajectories, not merely abstract chains. The six-row unit cycle uses different representatives at several joins and is **not** an actual orbit.

A rank factoring through A must weakly decrease along all the rows and strictly decrease along at least the first row. Identical summaries at the joins give a strict decrease from a rank value to itself, impossible. In particular, including the palindrome flag does not repair the obstruction. Any fixed clock phase t mod p is also obstructed on the product domain with all phases: traverse the cycle p times; phase returns, and every traversal includes a strict edge.

## 3. Arbitrarily wide exact witnesses

For an even-width block n of width L, write E_k(n)=n*(1+10^L+...+10^((k-1)L)). This is k copies of its canonical L-digit block. If T(n) has width L, then T(E_k(n))=E_k(T(n)): reversal of the concatenated word is k copies of the padded reversed block (valid even when n ends in zero), and the integer identity gives the claim with no interblock carry. Palindrome status is unchanged, histogram scales by k, and width scales by k. For k=1 mod 9, gcd(E_k(n),9)=g, and since L is even and 11 divides n, n mod 99 is preserved too (10^L ≡ 1 mod 99). Thus all three cycles lift to unbounded genuine widths and cannot be discarded by a finite width cutoff.

For the g=9 domain, the obstruction additionally survives the inclusion of any fixed finite list of residues modulo integers coprime to 10. Let M be their lcm. With b=10^L, choose k=M*ord_M(b) (M=1 is trivial). The geometric sum S_k(b) is divisible by M: group into ord_M(b)-length blocks, whose multipliers are all 1 mod M, and sum M identical residues. Then every lifted witness has residue zero mod M. All lifted witnesses remain in D_9 and are arbitrarily wide by multiplying k further. This statement is about the zero-residue domain, not arbitrary nonzero residue classes for M.

## 4. Constructive pivot: finite-pool collision rank

A different nonlinear resource which does not factor through an individual digit histogram is the number of distinct genuine synchronous tracks. For a fixed finite nonempty root set S, set X_t={T^t(s):s in S}; |X_(t+1)| <= |X_t|, since T is a function. If one can prove that every time X_t contains a palindrome there are two distinct x,y in X_t with T(x)=T(y), then |X_(t+1)| < |X_t| at each such clock. There are at most |S|-1 clocks containing any palindrome; after the last, every surviving track is a genuine positive decimal Lychrel seed. This is a precise sufficient all-time criterion, not a construction: the missing obligation is an inductive finite-root coupling that supplies collisions at every bad clock, including after previous mergers. Merely choosing all permutations of a starting block does not establish that obligation. A possible stronger coupling would supply an exact same-pair-sum sibling in X_t at each bad clock, using T's true folded-sum kernel. No such coupling has been found in this iteration.

## 5. Reproducibility and limitations

Run python3 verify.py in this directory. It checks every displayed witness using canonical integer reverse-add, the exact summary joins and the invariant residue domains, and several pumped widths. The symbolic proof above, not the finite checks, establishes the arbitrary-width and rank impossibility claims. The checks do not establish a forward-invariant subset with eventual safety. A narrower order-sensitive invariant subset is not excluded. No positive decimal Lychrel seed is certified. The private Serotine registration was blocked by AGENT_LIMIT; no workspace post was made. The local execution environment has no Lean executable, so no checked Lean 4.19 result is asserted.
