# Weighted double-hole collapse and asymmetric count birth

These are finite original-decimal identities, not recurring rank transfers.

Let Q=10^s, s>=2, W sufficiently large, and a finite list q_i of gap starts. Let X=10^(W+s)-1, K=Q²-1, S=sum_i 10^q_i, and S*=sum_i 10^(W-s-q_i). Assume all source hole blocks are in the nine interior of the blanket; for the count birth below require that the starts in S and S* are distinct and separated by at least 2s+2, including suitable end clearance. Long runs (at least 6s) readily ensure these hypotheses.

## Weighted double-hole collapse

If S=S*, 2<=C<=10 and 1<=a<=9, then

```
N=C X-a K S
F(N)=11 X-11 K S.
```

Indeed the outer cap width is one (C-1 has one digit), with reverse scalar coefficient 11-C. The negative hole a K, padded to 2s+1 digits in the nine interior, reverses to (11-a) K, including a=1 (leading padded zero). Reflected starts are W+s+1-(2s+1)-q=W-s-q. This is a collapse to common coefficient 11. The source already contains double-length holes.

## Asymmetric hole count birth

For general S not necessarily reflected, a=1 yields

```
N=C X-K S
Y=F(N)=11 X-K(S+10 S*).
```

Now K/99=1+10²+...+10^(2s-2). Hence

```
Y/99 = R_(W+s) - (K/99)(S+10 S*),
```

where R_j=(10^j-1)/9. The hypothesized non-overlap means this is a binary decimal digit word: each source hole removes s bits at q,q+2,...,q+2s-2; its reflected companion removes s bits at q*+1,q*+3,...,q*+2s-1. These pairs of sets are reflected across the full width W+s, so Y/99 is palindromic, starts/ends 1, and has exactly 2s zero bits per original hole. This is a genuine finite count birth replacing each isolated long negative hole by two clusters of isolated short gaps. It is not an actual return to the source family.

Both N and Y are nonpalindromic: the untouched outer caps of N compare C with 11-C, which are unequal for every integer C=2..10; Y's cap compares 11 with 99. The subtraction does not affect these caps due to clearance. The actual width of N is W+s+1; the reverse-add identities therefore use the true width, not an imposed head carry.

## Replay

The included `weighted-hole-replay.js` checks 567 weighted-collapse and 396 count-birth literal BigInt cases. Root independently checked 54 collapse and 24 asymmetric count-birth cases with disjoint reflected starts. Every stated original step and nonpal assertion passed. For the count birth, the quotient is literally checked to be binary-palindromic with the predicted zero count.

The count birth does not furnish an all-time construction: the next phases can retain asymmetry of the paired alternating clusters and impose a different local multiplier from that of the outer blanket. An actual recurrent precursor/role transfer is still open.
