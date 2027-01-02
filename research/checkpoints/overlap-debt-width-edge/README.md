# Exact overlapping outer-rank debt cancellation and Pal9 unequal-width component edge

**Scope.** These are original decimal reverse-and-add identities and two actual safe paths with a shared third iterate. The growing source width is a free parameter. The endpoints have distinct head roles; no repeated or unbounded component is proved. The independent literal formulas below explain the factor reblock, while the Lean module proves the full folded walks and original numeric safe width edge without relying on finite examples.

## Overlap (all independent s,l≥4)

Put B=10^s, L=10^l, P=BL, X=100 B L², R=B X=100 P². Take the unequal outer caps 11(B−1), 66(B−1) and the inner coefficient c=17L+72, with c−1=17L+71 a literal palindrome. Define

```
N=11(B−1)X+66(B−1)+c B(100L−1)
 =11R+6X+7183P−6B−66
 =11R+6X+7182P+(P−6B−66).
```

The inner subtraction overlaps the shorter edge of the outer cap; treating it as disjoint would give an incorrect reversal. The true width is W=2(s+l+2)=2 len(P)+4. Its high block is 1100, middle block of len(P) digits is 600L+7182, and low block is P−6B−66=(L−7)B+(B−66). As s,l≥4 these are nonoverlapping block strings; padded reversal of the low block is (44B/100−1)L+(L−1−6L/10)=44P/100−6L/10−1. Padded reversal of the middle block, multiplied by 10000, is 2817P+60B; padded reversal of the high block is 11. Hence

```
rev(N)=44R−60X−7183P+60B+11,
F(N)=55(R−1)−54B(X/B−1)=Y.
```

This is the exact debt cancellation of the unequal outer caps: the original outer shift X has been reblocked to the larger shift R=BX, with a minus factor, and inner negative signed term of rank u−s=2l+2. This increases a representation rank but not the literal width in this clock. Both N and Y have true width W, so the actual clock is F (flat). Their ordinary folds are

```
N: [5,4] 9^(s−2) [3,15] 9^l       even
Y: [10,8] 18^(s−2) [7,11] 0^l     even
Z=F(Y): [1,9,17] 18^(s−3) [16,9,2] 0^(l−1), c=0
```

The second clock is G (one extra decimal digit), true odd center0. In all three rows an ordinary odd pair is a direct nonpalindrome witness.

## Shorter literal Pal9 source (l=8+18j, j≥0)

Let U=768504132 and V=231495867768594132 (V a palindrome). The palindromic quotient is the literal concatenation P9=9^s U V^(2j) rev(U) 9^s; its half is u=9^s U V^j. Here juxtaposition is digit concatenation, not multiplication. Let M=10 P9, a literal Pal9 trailing rank1 source of width W−1. Its folded ordinary word, center4, is

```
[9]18^(s−1)
[16,13,14,13,5,4,5,4,5]
[4,5,4,5,13,14,13,14,13,14,13,14,13,14,13,5,4,5]^j
```

It undergoes two genuine growths:

```
F(M): [10,8]18^(s−2)[16,11]9^l  even W
F²(M): exactly the same folded word as Z=F²(N), odd W+1.
```

The normalized first G head [9,18] emits [10,8] and lands at (low,high,delay)=(1,1,9). The 18 stock loops this exact state. The stated 9-cell bridge emits [16,11]9^7 and ends at (0,0,5). The 18-cell tail tile emits 9^18 and returns to (0,0,5), including the actual mixed carry transition through (0,1,6) into (1,1,4/5), then (1,0,3) back to (0,0,5). The true source center4 at (0,0,5) produces the terminal9 and no separate center. Thus the first visible high18 stock and matched11 nine terminal are exact. The second G uses head [10,8,18]→[1,9,17], loops on 18, then [16,11,9]→[16,9,2] at the tail entrance. The remaining 9 stock has (1,1,0) and emits zeros; its actual even terminal yields odd center0. On the N side, N→Y uses flat (0,0) nine stock→18 and flat (1,1) nine stock→0; Y→Z last18 changes to (1,0,8), then [7,11,0]→[16,9,2] enters (0,0,0), terminal even also yields center0. The complete original port walks for every parameter are in Lean.

Consequently the literal equality is **F³(M)=F³(N)**, not an assumed equality of their first or second numeric images. Both sources and both first/second images are nonpalindromic by ordinary odd raw pairs; the common third image is nonpalindromic by a genuine high pair17 in the common folded second image with head1, using the original high-head safety implication.

## Verification and remaining gap

Lean establishes actual_width_edge with the original Realizes, CompleteStep, step, Palindrome and actual decimalLength: positive seeds of widths differing by exactly1, equal third iterates, and all intermediate/source/common images safe. For the explicit algebraically constructed literals, the formulas and checker separately verify the literal palindrome quotient representation. It is not claimed that the Lean existential names these particular integer formulas. The independent checker uses the original unpadded decimal reverse-and-add and all carries, including the true terminal, on ten independent (s,j) cases up to width698.

This is a same-component unequal-width edge with independently pumpable s and l subject to l=8+18j, plus a useful outer-rank reblock. It does not yet connect parameter values in a way proving an unbounded component. In particular merely changing the factor rank within the same physical width is not progress toward an infinite induction without a reciprocal actual edge.
