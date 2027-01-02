# Odd-outer Pal4 to defected Pal9 and Pal1

**Finite safe-component bridge only.** No recurring parameter translation or Lychrel witness is established. Let (f(n)=n+\operatorname{rev}_{10}(n)). For (u\ge1,\ell\ge5), put (s=2u+1,A=10^s,R=10^{s+\ell}). Concatenation is literal; powers of a digit mean repetitions. Define

- (O=(45)^u4), (P_4=O9^\ell O), (N=10P_4).
- (P_9=9^s68\,9^{\ell-3}86\,9^s).
- (P_1=18\,9^{s-2}6248\,9^{\ell-5}8426\,9^{s-2}81).

All three (P_i) are genuine palindromes. The true actual five-clock path from (N) has calendar FFGGG and values
[
\begin{aligned}
n_1&=(A+1)(5R-6),\\
n_2&=(10A-1)R-12A-1,\\
n_3&=(20A-31/10)R-13A-2,\\
n_4&=(110A-341/10)R-143A-11=11P_9,\\
n_5&=(1100A-3751/10)R-1573A-110.
\end{aligned}
]
Here (f(n_3)=f(10P_9)), and (f(n_5)=f(10P_1)). These are actual numerical common-next equalities, not virtual transitions.

### All-parameter arithmetic proof

Since (O=(5A-6)/11), (P_4=OR+R-A+O), hence (f(N)=11P_4=n_1). Decimal block normalization gives the following literal words (the listed zero-length stocks at the allowed boundary are empty):
[
\begin{array}{c|l}
n_1&5\,0^{s-1}4\,9^{\ell-1}3\,9^{s-1}4\\
n_2&9^s8\,9^{\ell-2}87\,9^s\\
n_4&10\,9^{s-1}658\,9^{\ell-4}856\,9^{s-2}89\\
n_5&10\,9^{s-1}6248\,9^{\ell-5}8426\,9^{s-3}890
\end{array}
]
Each row has the claimed true width and every digit is legal since (s\ge3,\ell\ge5). Reversing the exact words, equivalently evaluating their decimal block values, gives
[
\begin{aligned}
\operatorname{rev}(n_1)&=(5A-6)R-6A+5,\\
\operatorname{rev}(n_2)&=(10A-21/10)R-A-1,\\
\operatorname{rev}(n_4)&=(990A-341)R-1430A-99.
\end{aligned}
]
Adding these yields the claimed (n_2,n_3,n_5). Also (P_9=10AR-1-(31/10)R-13A) by digit deficits from the all-nine word, and (n_3=P_9+(10AR-1)).

For any ordinary palindrome (P) of true length (d) with nonzero units, the number (x=10^d+P-1) has digits (1\|(P-1)), padded to (d+1) positions. Decreasing the units digit by one changes the reversed padded value by (10^{d-1}). Thus (operatorname{rev}(x)=10(P-10^{d-1})+1), proving (f(x)=11P=f(10P)). This applies exactly to (n_3).

Finally set (Y=10P_1). Compare the literal word for (n_5) with the fixed-width reflection of (Y): the first three digits are respectively 109 and 018, the last three are 890 and 981, and all central digits coincide. The signed coefficient differences are ([1,-1,1]) and ([-1,1,-1]) at the two mirrored ends. They cancel exactly in the full mirrored raw digit-sum polynomial, proving (f(n_5)=f(Y)). No phantom central carry is introduced: the words have identical true widths, and their complete mirrored sums agree at every position, including the actual center if odd.

Safety: (N,Y,10P_9,n_5) have positive leading digit and trailing zero. (n_1) has distinct leading/units 5/4, (n_2) has mirrored boundary 8/7 mismatch, (n_3) has leading/units 1/8, and (n_4) has leading/units 1/9. Widths from (N) through (n_5) are (2s+\ell+1,2s+\ell+1,2s+\ell+1,2s+\ell+2,2s+\ell+3,2s+\ell+4).

The complementary odd-outer Pal5 second-state formula ((12A+1)R-10A+1) sums with (n_2) to (22A(R-1)); a sum identity is NOT a common-future connection. Neither the resulting Pal9 68/86 defect nor the Pal1 6248/8426 defect has an established reciprocal stock/rank return. The independent finite numeric checker exercises 196 parameter pairs, 980 literal clocks, both center parities, exact reversals and full raw equality at both alias endpoints. It supplements, rather than substitutes for, the all-parameter decimal block proof above.

### Component eligibility and Lean scope

The odd-outer Pal4 seed has digit sum congruent to 8 modulo 9; the complementary odd-outer Pal5 seed has digit sum 1 modulo 9. The original reverse-add operation doubles residues modulo 9, and 2 is invertible there. Thus neither nonzero-residue family can be in a safe component of the even-outer pure S families, which have residue zero, or of any multiple of a positive decimal repunit factor `10^r-1`. This precludes using the new finite bridge to settle that previously open pure even-branch rank shift.

The reusable leading-one/trailing-zero palindromic alias in the proof is separately formalized in `lean/P196/Foundations/PalLeadingAlias.lean`, using the unchanged original numeric semantics. The parent independently checked the exact Lean 4.19 source (blob `5f3e56cbeb12736f64a0b8da8258025e43f5bf91`) with warnings-as-errors and official lean4checker; its four theorem declarations have only propext and Quot.sound as axioms. This formalizes the generic alias, not the complete variable-stock five-clock relay. The latter is supported by the explicit decimal proof and independent numeric checker above.
