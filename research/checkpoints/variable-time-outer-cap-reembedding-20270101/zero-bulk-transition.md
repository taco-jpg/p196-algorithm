# Adaptive bulk-species continuation at clocks 12–13

Let T=10^(m+4), m>=10, with S and J as in README. The clock-12 half q is [8,12,11,7,0,5,8,9,6] 0^(m-5) [9,16].

A genuine same-sign alternative after the opposite-sign collapse is K=8997 T^2+4885 T+698500230. Its normalized word is 8997 0^m 4885 0^(m-5) 698500230. Pair sums exactly match F^12(S), so F(K)=F^13(S), with K nonpalindromic. The center pairs are 4+5=9 and 8+8=16; the outer low digits, in low-first order, are [0,3,2,0,0,5,8,9,6]. The actual width is 2m+12.

Neither clock 11 nor clock 12 permits a different-width same-next representative. At clock 11, output F^12(S) has leading digit 1, trailing digit 7. A putative source of the longer width would have no final carry and hence q_0<=1 at the high end, whereas its low end requires q_0=7 or 17. At clock 12, output F^13(S) has the same width as F^12(S) and leading digit 9, excluding a shorter source (one-digit growth always leads with 1). Larger source width is impossible by monotonicity. Combined with fixed-width uniqueness of q, the long zero corridor at clock 12 is unavoidable under all same-next aliases, not merely those at the initially chosen rank.

For reproducibility, append to certificate.py:
```python
q12=[8,12,11,7,0,5,8,9,6];a12='8997'
lo12=splits(q12,a12)+q12[4:]
C12=sum(x*10**i for i,x in enumerate(lo12))
assert C12==698500230
K=word(a12,(0,(1,0)),'4885',(0,(1,-5)),f'{C12:09d}')
assert pair_sums(K)==pair_sums(rows[12])
assert step(K)==step(rows[12]) and nonpal(K)
assert step(rows[12])[0][0]==9
```

This is a forced switch to a different bulk species, not an all-time proof. Need actual regenerative dynamics to restore the neutral corridor or maintain another nonpalindrome witness indefinitely.
