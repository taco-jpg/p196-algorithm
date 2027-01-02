# Exact palindromic trailing-zero coalescent relay

Let u>=2 and w>=1, v=u+w, L=4u+w, U_j=(10^j-1)/9. Put A equal to the usual decimal palindrome 5^u 9^v 5^u, and N0=10^u A. Define the palindrome
  P=1^(u-1) 20 1^(u-1) 9^w 1^(u-1) 02 1^(u-1)
of width L, and M=10P. Then the exact ordinary trajectory has
  N0 -> N1 -> N2 -> N3=11P=f(M).
The original clocks are F,G,F and widths L,L,L+1,L+1. All four states are nonpalindromes. N2 differs from M but has the same next original numeral, and indeed the same folded row. This is a finite coalescent role transfer from an arbitrary overlap rank u to a trailing-one-zero pal quotient; it is not a recursive return.

First, rev(N0)=A, so N1=A(10^u+1). In low-to-high decimal addition, the unnormalized column sums occur in bands
  5^u,14^u,18^w,14^u,5^u.
The actual carry starts0, switches on at the first14, persists through the two 14 bands and the 18 band, then switches off at the first final5. Thus N1 is exactly the decimal word, highest-digit first,
  5^(u-1) 6 5^u 9^w 5^(u-1) 4 5^u.
It has width L; the paired marker6 vs4 gives a mismatch. In numeric form
  N1=5 U_L+4*10^(2u) U_w+10^(L-u)-10^u.
The base term 5 U_L+4*10^(2u) U_w is palindromic (5^(2u)9^w5^(2u)). Reversing the two marker changes therefore gives 10^(u-1)-10^(L-u-1). Adding,
  N2=10 U_L+8*10^(2u) U_w+9*(10^(L-u-1)-10^(u-1))
    =10^L+P-1,
where
  P=U_L+8*10^(2u) U_w+9*(10^(L-u-1)-10^(u-1)).
In the last expression, adding9 to the singleton base1 at low-index L-u-1 gives a0 and the next higher digit2; subtracting9 from base1 at low-index u-1 gives a2 and borrows from the next higher digit to make0. The central +8 gives exactly w copies9. Since u>=2, caps are disjoint and the extreme digits stay1. Hence P is the literal palindrome defined above, with width L.

N2 is the word obtained by prepending1 to P, deleting its last1, and appending0. Therefore rev(N2)=10P-10^L+1 (the leading padded0 is discarded). Thus f(N2)=11P=f(10P), and the width of N2 is L+1. Both N2 and M end0 with leading1, hence are nonpalindromes. Their folded row equality can also be seen directly: for M, q_i=p_i+p_(i-1) with p_-1=0 and p bits indexed from the units of pal P; N2 shifts the internal digits of P by one in the opposite direction, so the same sums appear. At a true odd center the single digit is the same by palindrome symmetry. No changed or padded reversal is used in the identity.

Finally N3=11P has width L+1 (since P leads1 and P<2*10^(L-1)). It is the true F output of M=10P. The overlapped adjacent digit sums of P include at least10, because w>=1 and central9's meet neighboring1 (or other9). Hence actual F has some carry. A true same-width reverse-add output cannot be a palindrome if it has any carry: equality of mirrored emitted digits would force incoming carry bits equal to their reflected outgoing bits (difference of magnitude<=1 cannot cancel a nonzero multiple10), then starting from both zero exterior carries inductively every carry would be zero, including the true center. Thus N3 is nonpalindrome. N0 itself has leading5 and units0. The widths and safety of all four original rows follow.

The special w=0 instead gives a carry-free f(M) and an actual palindrome, so it is excluded. Nothing here proves further recurrence of pal quotient roles or infinite safety. It is an exact original arithmetic finite bridge, not a Lean kernel theorem.