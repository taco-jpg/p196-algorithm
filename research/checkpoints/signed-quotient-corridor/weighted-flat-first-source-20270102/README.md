# Exact weighted flat-first hit sources, with true center
2027-01-02. Independent continuation of d0c384a524a19522b45249c5908c39fd1d463bca and weighted-growth-hit-source. Latest public references and latest repository commits show no established decimal existence proof. We complete the previously missing first-flat branch of the literal two-clock source counting problem, not the native local staggered-wall search. No infinite safety claim.

## Exact theorem
For actual M-digit positive integers N, write A for original reverse-and-add and m=floor(M/2). Let FF and FG denote first step flat and second step flat/growing respectively, with A(A(N)) palindromic. There are at most 54^m (even M) or 4*54^m (odd M) FF sources, and at most 10*11^m FG sources of either parity. These are upper bounds for all literal integers, so hold also in the divisible-11 sector. Combining the preceding weighted-growth-hit-source theorem (3*66^m even, 40*66^m odd) gives a bound of 14*66^m even and 54*66^m odd for ALL second-clock palindrome hits irrespective of both width calendars. The exact FF/FG residue DP below counts the divisible-11 sources, not just target masks.

## Proof
Read the original decimal digits exterior inward, with true width M, pair i,j=M-1-i. The raw sum q=n_i+n_j is symmetric, 0<=q<=18. Let e be the first addition carries. Since first step F, begin e_0=e_M=0. At a cut take l=e_i,h=e_(j+1); guess b=e_j and require floor((q+b)/10)=h. Then a=floor((q+l)/10), y=(q+l)%10, z=(q+b)%10, r=y+z. Transition to (a,b). Both first-step digits are exact; the second raw sum r is symmetric in the same physical width.

For FF, a flat palindrome resulting from symmetric raw sums r has NO second addition carry: if second carry f starts and ends 0, equality of digits at reflected i,j implies f_i-f_j=10(f_(i+1)-f_(j+1)). Both sides can agree only at zero, so f_i=f_j and f_(i+1)=f_(j+1). Combining adjacent reflected equalities gives f_i=f_(i+1) for each interior i (including the center); boundaries force all f=0. Conversely all r<=9 yields carry-free palindrome. Thus retain precisely r<=9 on each edge. Even terminal l=h; odd terminal choose original center digit d, q=2d, require floor((q+l)/10)=h and 2*((q+l)%10)<=9.

For FG, second carry stream f begins 0 and ends 1. Augment cut state to (l,h,L,H,p)=(e_i,e_(j+1),f_i,f_(j+1), previous high second output digit). Initially (0,0,0,1,1), with p the true newly added leading digit. Compute A0=floor((r+L)/10), Y=(r+L)%10 and require Y=p. Guess B=f_j with floor((r+B)/10)=H. Set next state (a,b,A0,B,(r+B)%10). The comparison matches the physical second output at i to output at M-i, rather than old mirror M-1-i. Even terminal l=h and L=H: the leftover second digit at m is the self-reflected center. Odd terminal chooses actual original center d, requires floor((2d+l)/10)=h, puts r=2*((2d+l)%10), and requires floor((r+L)/10)=H and (r+L)%10=p. This accounts for the last shifted reflection comparison. These conditions are necessary and sufficient: accepted complete carry streams satisfy ordinary digit equations at every column and the true center, hence are unique for each literal input. Since every comparison uses the actual grown width and the leading digit is 1, no phantom leading zero occurs.

Each edge has weight w(q)=10-|q-9|, the number of low/high splits. At the first pair omit the split with high digit zero; at M=1 omit center digit zero. For exact divisibility by 11, accumulate mod 11: add (-1)^i(2u-q) in even width and (-1)^i q in odd width, where u is the low original digit. Odd center adds (-1)^m d. Accept residue zero. These are ordinary decimal evaluation modulo 11. All width and parity conditions are exact. Ignoring first-pair leading restriction and residue can only increase counts.

## Integer matrix bounds
FF has four states (l,h), lex order. Its weighted matrix is [[15,15,0,0],[0,10,35,35],[15,10,10,0],[0,0,35,40]]. Let v=(284353681,737675106,264742011,662214301). Exactly Bv<=54v, 284353681*t_even<=v and 94784560*t_odd<=v. Hence start potential divided by the terminal constants gives <=1 even and <4 odd.

FG has fourteen reachable states; their order, sparse matrix, terminals and potential are in Core.lean and independently generated in verify.py. Starting v0=1 and iterating v_(k+1)=1+Bv_k seven times gives Bv<=11v. Both terminal vectors satisfy 1775619*t<=v; start potential is 16623073 <10*1775619. Nonnegative matrix induction proves both bounds. This is a finite integer certificate, not a numerical eigenvalue approximation.

## Executed checks
Exhausted all 999999 positive integers through width six, comparing original literal reversal against both calendar counts and their modulo-11 refinements. Zero discrepancies. Exact count rows (M, FF all, FF divisible11, FG all, FG divisible11):
1 2 0 0 0
2 10 2 0 0
3 60 3 5 5
4 500 48 20 4
5 2600 260 0 0
6 30250 2765 470 45
8 1678750 152634 2750 279
10 90500000 8227460 32030 2961
20 41346028261718750 3758729841981259 5023505750 456771260
40 8683483469080326951980590820312500 789407588098211541089129441672319 101418226607911506470 9219838875818872900
Widths >6 are DP results, not literal exhaustive runs. Executed integer supervector checks for all 18 states. Core.lean is an uncompiled finite-certificate draft, not the complete original-word adapter. No local Lean installation; Serotine join returned AGENT_LIMIT. No paid credits or Work/Codex used.

## Remaining constructive gap
This closes the two-clock source-language accounting across all width calendars. The much smaller FG source growth factor 11 compared with 54 for FF and 66 for G-first distinguishes the danger of different width schedules. It does not prove the distribution of later iterates is uniform, and cannot be summed over time as an avoidance proof. We have not found a finite forward-invariant seed family; existence remains open.
