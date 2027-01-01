# Stateful growing tag rules, two physical macros, and cut-monoid closure

2026-12-31 Pacific. **Status: UNRESOLVED.** Two exact productive, all-stock rules, not an inductive closed system and not a decimal Lychrel existence result. No Lean kernel check was performed. Independent algebraic lane, not a rerun of the native variable-deletion/anticipation product or fixed-P cap scan. Related native source blob 087749148ebdef0a9b74e12f10052b12d49ff0bd.

## 1. Exact raw fold and safety

Use the original decimal reverse-and-add, no padded leading zero in the actual number. For actual digits a_i in low-to-high order, length L, let q_i=a_i+a_(L-1-i). The full raw list is symmetric. Represent it by outer-to-inner pair sums p and, at odd width, the true center digit d (raw central sum 2d). Any such p with p_0>0 and entries 0..18 is realizable: choose high digit min(9,p_i), low digit p_i-high; choose the given center. The successor is uniquely determined by the folded data, even if the current integer is not.

Set c_0=0, e_i=(q_i+c_i) mod 10, c_(i+1)=floor((q_i+c_i)/10). F means c_L=0, G means c_L=1. In F the output digits are e_0..e_(L-1); in G append actual leading 1. In F a palindrome requires e_i=e_(L-1-i), hence c_i=c_(L-1-i) and c_(i+1)=c_(L-i), since their differences are bounded by 1. These imply c_i=c_(i+2), c_0=c_1=0, so all carries vanish. Conversely no carry produces a palindrome. Thus any full raw q>=10 excludes a palindrome at an F output. A G output has leading digit 1 and trailing q_0 mod 10; q_0 != 11 suffices for nonpal since growth excludes q_0<9. All guards below are actual clocks.

## 2. Two productive exact rules

For k>=9 take positive seed with decimal string 8 (233)^k 5 0^(3k+1), of width 6k+3. Its fold is (8,(2,3,3)^k), true center 5. It is not a palindrome. All cap lengths below are 6 pairs at each end. Define states:

|state|head P|tail S|center|queue|
|---|---|---|---|---|
|A|8,2,3,3,2,3|2,3,3,2,3,3|5|32 (332)^(k-5) 33|
|B|6,9,5,8,8,4|4,8,8,4,9,13|6|88 (488)^(k-4)|
|C|5,6,4,11,8,6|12,6,1,1,2,10|8|(12,8,8)^(k-3)|

Here strings such as 32 denote *lists of pair sums*, not ordinary decimal numbers. State A -> B is four actual clocks F,G,F,G, head 8->16->7->15->6, deletes u=(3,2), maps retained W by phi(2)=4, phi(3)=8, appends v=(4,8,8). Indeed phi((332)^(k-5)33) v=(884)^(k-5)88(488)=88(488)^(k-4).

State B -> C is five actual clocks F,G,F,F,G, head 6->12->3->7->14->5, deletes u=(8,8), maps retained W by psi(4)=12, psi(8)=8, appends v=(12,8,8). Indeed psi((488)^(k-4)) v=(12,8,8)^(k-3). Both rules strictly grow the actual decimal width by two and the queue length by one; both preserve all true intermediate nonpalindromicity. Both are nonidentity retained maps, with two distinct symbols. There is no underflow for k>=9. State C has no supplied outgoing rule. The cap padding here is only a common cut placement, NOT leading-zero padding.

### First macro direct decimal identities
For k>=2 the successive actual high-to-low decimal strings are:
```
8 (233)^k 5 0^(3k+1)
8 (233)^(k-1) 2340 (332)^k 8
16 (466)^(k-1) 4670764 (664)^(k-2) 6656
821 (311)^(k-1) 3784 (113)^(k-1) 117
1532 (622)^(k-1) 8657 (226)^(k-1) 245
```
The first F carries from the center 10 into its high neighbor; the first G carries at both outer raw 16 values and resets on neighboring raw <=7. The next F has raw interior (12,10,10) with incoming and outgoing carry 1; it resets at the paired inner 7 and outer 7. The next G carries at outer 15 and at the two inner 15 values, and all ordinary repeated raw columns (6,2,2) have carry 0. These give the listed strings by direct digit addition. The final fold is (6,9,5,(8,8,4)^(k-1),9,13), center 6. The seed and every output are nonpal by the guards (or explicit digits). The G heads 16 and 15 are not 11.

### Simultaneous period insertion proof of both macros for every k>=9
This is a proof in the width parameter, NOT a proof of infinite time. Let i=12 in outer-to-inner pair coordinates, and insert another copy of the three consecutive raw pair sums at that cut. The full raw stream gets a three-column insertion at i and a reflected three-column insertion on the high side. If c_i=c_(i+3) and c_(L-i-3)=c_(L-i), the low and reflected high carry loops can be repeated, with all other original carries and true leading and center output digits unchanged. This follows by determinism of the elementary carry recurrence. In F, the two inserted digit blocks align at output pair cut i. In G, the extra leading 1 shifts the high insertion by one pair. If e_(L-i)=e_(L-i-3), it can be commuted one place left: the high digit substring a b c a with duplication of b c a after a equals duplication of a b c before a. Thus both output sides have insertion at i, with the repeated output pair block equal to the original three output pair sums there. The same cut remains inside the true ordinary region, and the width increases by six. For all repetitions the boundary carries and overlap equality remain unchanged. Consequently this simultaneous insertion lemma inducts over k, starting with k=9, through the fixed nine actual clocks.

Exact finite carry table at k=9. Each displayed carry is the common value at both endpoints of that three-column loop. H gives e_(L-i)=e_(L-i-3) (also checked at F, where not needed). Center '-' means even actual width. MaxRaw includes twice the true center when present.

|clock|L|head|center|block at i|low loop c|high loop c|G|H|MaxRaw|
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
|0|57|8|5|3,2,3|0|0|0|3|10|
|1|57|16|0|6,4,6|0|0|1|6|16|
|2|58|7|-|12,10,10|1|1|0|1|13|
|3|58|15|-|6,2,2|0|0|1|2|15|
|4|59|6|6|8,8,4|0|0|0|4|13|
|5|59|12|3|16,16,8|0|1|1|9|18|
|6|60|3|-|15,14,15|1|1|0|6|17|
|7|60|7|-|12,10,12|1|1|0|3|18|
|8|60|14|-|6,2,6|0|0|1|6|17|
|9|61|5|8|12,8,8|0|1|0|9|16|

Rows 0,4,9 have exactly the caps and queue forms above. At each F clock in 0..8 a raw >=10 remains (pumping only duplicates columns); at every G clock its head is respectively 16,15,12,14, not 11. Thus the proof covers every true clock and center for arbitrarily large stock. It does not prove repeatability beyond C. The finite table can be reproduced by verify.py in this directory, and the proof of extension is the insertion lemma, not the finite checks.

## 3. Charge obstruction to freely pumpable interval-alphabet gauges
A stateful rule A->B deletes u, appends v and maps retained W letterwise by f, with fixed physical caps, odd input/output widths and a fixed T actual clocks containing two G events. Assume the rule accepts insertions of xx and of (x+1,x,y,y+1) into the retained W with unchanged rule and caps, for every relevant x,y in a contiguous raw alphabet I. These are *extra pumpability hypotheses*, not automatic for a reachable queue. Let q(x)=x be the raw pair sum, f(x) in 0..18.

Modulo 9, true reverse-and-add multiplies the integer's residue by 2 each clock; a paired-sum column contributes its q to digit sum. Comparing W with W containing xx, the input difference mod9 is 2x and output difference is 2f(x), so f(x)=2^T x (mod9).

Modulo 11, every output after the first even-width input is divisible by 11, including the odd output here; divisibility is preserved for any later width. An even-length insertion does not change the alternating sign of the following columns. Compare the neutral quartet insertion. Because all output numbers are divisible by 11, f(x+1)-f(x)=f(y+1)-f(y) (mod11) (an overall sign depending on the cut cancels). Mod9 the same differences are all 2^T. As integer differences in [-18,18], congruence mod99 makes them equal exactly. Hence f(x)=d x+b on I, d congruent to 2^T mod9, and |d|*(max I-min I)<=18. This does not assume f is a permutation or that heads are stationary.

For I=0..18, d=+1 or -1; the only possible maps are identity when T=0 mod6 and x->18-x when T=3 mod6. In particular no freely pumpable full interval for four or five clocks. For T=4 mod6, d congruent 7 mod9, minimum absolute slope 2, so the interval span is at most 9; for T=2 the actual multiplier is 4, so span<=4. Correct general table: T mod6 = 0,1,2,3,4,5 has least absolute slope 1,2,4,1,2,4 respectively, giving maximum span 18,9,4,18,9,4. This rules out large free interval alphabets, not sparse constrained or neutral-residue-only languages. In particular the productive rules in section 2 do not meet arbitrary insertion hypotheses (their periodic block order is essential).

## 4. Generation/cut monoid, including noninvertible retained maps
A sufficient finite algebraic closure test for a proposed finite list of physical rules, independent of a fixed head. Let finite states s encode head, tail, true parity and center. A rule rho=(s,t,u,v,phi) has actual physical validity/safety guard E_rho on its retained suffix W, not merely an accepted body or arithmetic congruence. It rewrites uW -> phi(W)v. Rule calendars are fixed finite words in F/G and are allowed to vary with state. Suppose the E_rho are regular (as for fixed bounded-lag physical finite transducer checks with exact terminal and safety guards). Let H be the finite semigroup of letter maps generated by the phi, with identity included; maps may be noninvertible and may be extended arbitrarily off the relevant alphabet. Choose a finite recognizing monoid mu for all E_rho and for the coverage languages u E_rho; it can also recognize any proposed regular state invariant. Construct
eta(w)=(mu(psi(w)))_(psi in H).
Its image M is a finite monoid. Each phi induces a well-defined endomorphism Phi by coordinate selection psi -> psi composed with phi, so eta(phi(w))=Phi(eta(w)). No inverse gauge required.

For type sets I_s subset M, verify:
* Coverage: every word with eta(w) in I_s lies in the union of u E_rho over outgoing rules. Since mu recognizes coverage languages, this is a finite inclusion. It includes prefix existence and no underflow.
* For every rule and x in M with eta(u)x in I_s and x belonging to the recognized E_rho, require Phi(x)eta(v) in I_t.
* A concrete initial queue type belongs to I_s, its fold realizes a positive nonpal integer with the exact state. Every guard guarantees actual ordinary clocks and excludes palindromes at every output. If |v|-|u|>0 queue stock grows; more generally physical pair growth is |v|-|u| + (cap count at t minus cap count at s), with parity fixed and two-growth giving +1.

Then induction yields a genuine infinite safe orbit. Coverage is essential: factorization of a monoid type eta(u)x alone does not establish the actual prefix of every representative. Conversely, if a finite rule system admits a regular inductive state language, including those languages in mu yields type sets satisfying these conditions. This is an algebraic completeness statement relative to regular inductive languages and supplied physical guards; not a passing instance.

## 5. Remaining blocker
The exact A->B->C rules solve the physical changing-cap, nonidentity two-symbol, positive-stock transfer on a constrained periodic input family. They do not solve recurrence. The C cap has no certified return, and continuing the same periodic family tends to propagate boundary defects; increasing the cap with time is not a finite state certificate. The next useful target is an exact C successor returning to a previously admitted type or a different finite rule set with all coverage and closure checks satisfied. A proof must preserve the real center and every ordinary intermediate clock, not merely the pumped body. No claim of an all-time finite seed or of kernel verification.
