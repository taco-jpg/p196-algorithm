# Nested raw-nine regeneration and delayed high-rank entry
2027-01-02 Pacific. Original paper-level parametric theorem and executed Python exact-integer corroboration, with an independently verified Lean 4.19 arithmetic/finite original-step layer. The complete parametric FGF and contact-epoch arguments remain paper proofs. Not a Lychrel existence proof.

## 1. Immediate high-rank birth obstruction
Let n have true width w, raw symmetric digit-pair tape q, no centered 18 stock, and suppose step(n) creates a centered 18 stock of length >=3 and is nonpalindromic. Then no R_e=10^e-1 with e>w/2 divides step(n).
Indeed the stock regeneration gate in stock-epoch-rank-budget.md forces a centered raw9 plateau in n, with zero physical incoming carry. A rank e>w/2 has a singleton central folded column, whose value is 9. (The source width is even, since a central raw9 cannot occur at an odd true center.) A rank e>w is impossible: the output has width <=w+1 and in the growth case starts 1, not an all-nine word. For e<=w, fold q modulo e. Each cyclic rotation evaluates to a positive multiple of R_e, with quotient in 1..4 since each column has <=2 entries, each <=18. Thus Q_j=10v_j-v_(j-1), with 1<=v_j<=4. Symmetry of q and divisibility of its evaluation imply 99V(10^-1)=0 mod R_e by the same cyclic carry calculation as the pinned README. The ordinary e-digit carry word has period dividing gcd(e,2). The singleton 9 forces adjacent carries 1,1; hence every carry is 1 and every folded sum is 9. All physical raw entries are <=9, so the addition has no carries and is palindromic, contradiction. This rules out simultaneous nonpalindromic stock birth and high-rank birth across both true width branches. It does not rule out delayed birth.

## 2. Arbitrarily long nested payloads with exact FGF regeneration
Let W be any concatenation of blocks [9] and [4,4,14,14] of total length s>=0. Define the LSD-side raw half H=[5,13,14] ++ W ++ [4], full raw q0=H ++ reverse(H), true width w=2s+8. Realize it by assigning the low digit max(0,x-9) and reflected high digit min(9,x) for each cell of H. This gives a positive, nonpalindromic integer N0 (leading 5, units 0). The reversed leading zero is omitted in the ordinary integer operation, without changing any column. Let Ni=step^i(N0), e=2s+6, K=2s+3.

Exact full raw tapes, with reflected caps implicit:
q0 = H | reverse(H)
q1 = 11,7, 9^(2s+4), 7,11
q2 = 2,9,16, 18^K, 16,9,2
q3 = 5,9,13, 18^K, 13,9,5.

The width calendar is FGF: w,w,w+1,w+1. Stock sizes 0,0,K,K. All four integers are nonpalindromic. No factor or alias substitution.

For the first F, use outer-to-inner port (a,b) = incoming low carry and outgoing high carry. A raw x with new inner port (l,h) has digits p=x+a-10l and t=x+h-10b. At output raw9 the entire exact edge table is:
00 --4--> 01; 01 --9--> 01; 01 --14--> 11; 11 --14--> 10; 10 --9--> 10; 10 --4--> 00.
The exterior 5,13 maps 00 -> 01 -> 11 with output raw11,7. The next 14 maps 11 -> 10, each W block returns 10 to itself, and the terminal 4 maps 10 -> 00, meeting the true even center. The first output has unequal endpoint digits 5,6. The G step from q1 has LSD output digits [1,8,9^(2s+4),7,1,1] (the first 11 sets carry1, 7 resets it, 9s carry0, reflected 7 remains 7, final 11 produces 1 and overflow1); hence
N2 = 118*10^e-19,
whose ordinary decimal word is 117 | 9^K | 981 (for K>=3).
The F from q2 has LSD digits [2,9,6,9^K,7,0,3], so
N3 = 307 | 9^K | 692 = 308 R_e.
N2 is nonpalindromic (second digits from opposite ends differ); N3 has endpoints 3,2. The source and N1 both have digit mass 9(s+4), so neither has a rank above w/2: for such a rank the cap-complement decomposition forces mass 9e'. N2 has mass 9e but 117+981!=999, so no high rank. N3 has mass 9e and exact maximal rank e. Hence delayed high-rank entry is genuine, and is exactly two clocks after the raw9 plateau. For each s divisible by 4 there are at least 2^(s/4) distinct initial raw tapes by choosing each four-cell word 9999 or 441414. They are not persistent payloads: q1 coalesces and N2 is identical. This is a genuine many-to-one entrance, not an inductive return.

Smallest exhibited seed (empty W):
59940540 -> 64445535 -> 117999981 -> 307999692 = 308*(10^6-1).

## 3. All-clock safe high-rank phase up to first cap contact
This extends the three-clock construction without checking a fixed offset. For any positive n=D R_e of width w<2e, write h=w-e and A=D-1. If h>0, n has padded complementary caps A and 10^h-1-A with centered 9^(2e-w). (For h=0 the all-nine case has D=1.) The actual reversed integer is (10^h-rev_h(A)) R_e, where rev_h uses exactly h positions and leading zeros may disappear in the resulting integer. Consequently
D_next=10^h+1+A-rev_h(A) == 2 (mod 9).
This is exact for every step while w<2e, regardless of growth. For a palindrome with complementary caps and h>0, A must be digitwise anti-reflected, so h is even and digitSum(A)=9h/2, giving D==1 (mod9). Thus every next state whose width remains <2e is nonpalindromic. At the first width 2e, the same complement representation applies unless D=10^e+1, the all-nine word; the latter cannot be produced by a width-growing step (which starts with 1). Hence this first contact is also nonpalindromic. The initial N3 is explicitly nonpalindromic.

In particular the new seed has a fully proved paper-level safe phase from N0 through first width 2e, retaining R_e from N3 onward. It lasts at least K=2s+3 additional physical clocks and at most 5K, since width growth by one costs one exact central-stock cell and there are at most four consecutive F clocks (outer raw sum at least doubles until a G). This is a uniform theorem, not finite-only evidence. It is NOT infinite: the contact cap width reaches e. D at contact is 2 mod9, and is obtained by the exact scalar recursion from D=308 independently of e until contact. The remaining nonlinear task is to return from a true contact state into a new raw-nine entrance with larger stock/rank; no such return has been demonstrated. The many-to-one W payload cannot be treated as preserved memory.

## 4. Verification
Python companion executed locally: 711 parametric payloads; 162485 post-entry genuine reverse-add clocks through first contact; all assertions passed. This includes 511 exhaustive four-cell block choices and 200 deterministic random variable-block words. The development probe initially miscounted stock on odd widths; it was corrected before the final regression and the incorrect trial was not used as evidence. The final proof uses the exact width and K=2s+3.
The original author's runtime lacked Lean/lake; attempted release host resolution failed. The corrected [NestedNineDelayedRank.lean](NestedNineDelayedRank.lean), exact Git blob `a59c5c0a4bf47abd2716521f4f579d5078d84e95`, preserves the seven original theorem propositions and passes independent strict Lean 4.19.0 (`-t 0`, warnings as errors) replay and root official `lean4checker` replay (seven endpoints, exit 0). `singleton_nine` and `f_nine_edges` use only `propext`, `Classical.choice`, and `Quot.sound`; `delayed_entry_value`, `quotient_next_residue`, `complementary_pal_quotient_excluded`, and `concrete_prefix_safe` use only `propext` and `Quot.sound`; `concrete_three_clocks` uses no axioms. These endpoints formalize local arithmetic and the finite original-step example only: the arbitrary-W physical FGF carry/center bridge, general rank obstruction and all-clock safety until first cap contact remain independently reviewed paper arguments, not fully formalized original-step theorems. The original Lychrel196.step, checker and open existence proposition are unchanged. Serotine registration was rejected with AGENT_LIMIT. Both pinned original checkpoint files were recovered. Repository current state remains explicitly unresolved.

## 5. Explicit contact failure of the smallest instance
The empty-word example is NOT a Lychrel seed: first exact width 12 is reached at clock 11 (157024842975), then its actual orbit continues 736273263726 -> 1363635636363 -> 5000000999994 -> 9999990999999, a palindrome at clock 15. This was checked with ordinary exact integer reversal after the main regression. Thus the safe phase is genuinely bounded by contact, and the smallest instance does not close the renewal. No claim about all other ranks after contact follows from this counterexample.
