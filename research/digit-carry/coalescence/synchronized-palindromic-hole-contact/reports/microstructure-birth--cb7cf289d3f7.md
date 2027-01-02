# Complementary microstructure count birth

Finite original-decimal reverse-and-add construction. No recurrence is known.

Let s>=2, Q=10^s, and x a palindromic s-digit padded word over {0,9}. Put B=x+1, K=B(Q-1). Its padded 2s-digit expansion is the concatenation of x and the digitwise complement of x:

```
K=xQ+(Q-1-x).
K*=Q²-1-K=rev_(2s)(K).
```

Both K and K* are positive and have only digits 0 or 9. Each has exactly s nines. Let T=10^(W+s)-1 and S=sum 10^q_i be a sparse asymmetric set of hole starts; let S*=sum 10^(W-s-q_i). Assume both sets and each other are separated by at least 2s+2, with end clearance (e.g. q/s=6,14 and their reflected starts, W=40s). The actual source and two consecutive images are

```
N0=T-K S
N1=2T-K S-K* S*
N2=11[T-K S-K* S*].
```

Indeed reversal of the all-nine blanket T reflects each subtracted padded hole to K* at q*. At N1, the coefficient-two outer blanket has one additional leading digit, and both hole packets are now present. Reversal of each padded block of length 2s+1 multiplies its 2s-digit reversal by 10, while the extra global width cancels the shift in position. Thus N1's reverse has blanket coefficient 9 and subtracted hole coefficients 10K,10K* on the corresponding positions; adding gives N2 exactly.

N0 is nonpalindromic because the source supports S and its reflected S* are distinct and disjoint, and K,K*>0. N1 has untouched outer caps of outer coefficient 2 vs reverse multiplier 9, and N2 has coefficient 11 vs 99, so both are nonpalindromic. Finally

```
N2/99 = R_(W+s) - (K/9) S - (K*/9) S*
```

is a literal binary palindromic decimal quotient with arbitrary complementary pal-bit microstructure in each of its mirrored blocks. It contains exactly 2s zero bits per original one-sided hole. In particular this is a genuine count birth of new bit gaps, not merely a factor-divisibility coincidence.

## Scope and direct alias obstruction

For a safe literal palindromic binary quotient m (ending 1), N=99m cannot have a same-next digitwise-0/9 representative. The same-width obstruction can be read from the lag-two multiplication borrow beta. Let M=digits(m), d_i be m's bits, a_i=d_i-d_(i-2), r_i=a_i-(beta_(i+1)-beta_i). Then n_i=9 beta_(i+1)-r_i with r_i in {-1,0,1}. At actual width M+1, if all pair sums are multiples9, then r_i+r_(M-i)=0. Palindrome of m gives a_(M-i)=-a_(i+1). Any r_i nonzero forces a_(i+1) of the same sign and the borrow already latched, hence r_(i+1) same sign. Repeating forces a_i and a_(i+2) of the same strict sign, impossible for bits. Thus n digitwise0/9. At actual width M+2, the pal bit terms cancel exactly in raw pair sums; if all multiples9, equality of borrow-bit sums forces beta reflection around cut M+2, each strict lag-two comparison must switch the borrow, and r_i=0 again. In either case 11m=n/9 is binary; convolution with 11 implies m has no adjacent ones, so n itself is palindrome, contradicting safety. A different-width same-next source is impossible because N necessarily grows (LSD9), whereas a wider digitwise0/9 source must be flat, leading9, and hence its next integer starts9 rather than1. This excludes immediate alias, not actual later role renewal.

Root independently checked 74 actual original-decimal microstructure cases through both clocks, all states nonpal and final quotient literal binary-pal. An actual subsequent return to a wider asymmetric source remains open.
