# Arbitrary palindrome payload literal99 relay

Let P be a binary palindrome word of length m beginning and ending with a single 0, containing at least one 1-run, with all 1-runs and all internal 0-runs of length at least 4. Interpret P as a padded decimal integer. Define W0=10·P (word concatenation, i.e. integer 10^(m+1)+P), N0=99W0.

W0 begins100, so 99W0 has short product width m+3 rather than padded m+4. In its signed base-10 coefficient normalization q_i=w_(i−2)−w_i, borrow β_(i+1) is 1 iff q_i−β_i<0. For each ordinary index except leading boundary, the no-isolated internal bits imply β_(i+1)=w_i by induction: when lag-two endpoints differ, the borrow equals the current bit; when endpoints agree, their middle bit equals them. At the isolated leading 1, virtual high zero keeps that borrow one additional column before clearing. Thus the reversed padded borrow integer V=10 R_w(W0)+1. Using the exact short-width quotient formula W1=W0+(V−R_w(W0))/10, and R_w(W0)=100P+1 (P padded palindrome), gives

    W1 = 10^(m+1) + 91P + 1.

The signed convolution of P with z²−z+1 has coefficients p_i+p_(i−2)−p_(i−1), all 0 or 1 by no isolated runs. Adding the two endpoint 1s yields a literal binary palindrome W1 of length m+2, beginning and ending11. Thus N1=99W1 has full product width m+4, one more true digit than N0, and N1 is nonpalindrome (starts1, ends9).

Since W1 is a palindrome and N1 full, next quotient W2 is simply its reversed borrow tape. At each internal P 1-run of length≥4, signed coefficient stencil gives [1,0,1^(length−2),0,1] in W1, with zeros until next run; the internal 0-run length≥4 separates these stencils. The stride-two borrow for W1 agrees with p_i after index4 through index m−1: a 1-run's first position sees an earlier zero, yielding borrow1, and its first following zero sees an earlier one, clearing the borrow. Remaining equal positions propagate that bit. At the first four positions W1=1101, giving borrow1100; at the last padded positions after P, the borrow is 010. Therefore

    W2 = 1100 · P[4:] · 010.

P is palindrome, so its high-to-low and low-to-high strings coincide. W2 is binary, length m+3, beginning11 and ending0; N2=99W2 thus has full width m+5, one more digit than N1. N0,N2 end0 and are nonpalindromes. This is an actual safe GG relay for arbitrary independently variable symmetric run lengths, preserving every internal payload run (only first four symbols replaced and terminal 010 appended). It is a finite relay; no renewal established.

The earlier two-clock a=2 single-stock family is its special case P=0·1^b·0, b≥4. A separate a=3 endpoint gives a pure sparse factor timer; neither exit currently has a closed recurrence.


Packet blob: `3b43b79b40b0cd9b278cf6a0b1ed0beb81225b3e`. Run `node verify-payload.mjs`. Independently root replayed the 1,200 literal original-arithmetic tests and confirmed the immutable SHA.
