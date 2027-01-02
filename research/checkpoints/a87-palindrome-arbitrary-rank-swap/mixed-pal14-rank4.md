# Mixed Pal1 / Pal4 rank-four coalescence

Write (f(n)=n+\operatorname{rev}(n)). For independent (h,k\ge0), put (j=2h+1,t=2k). Juxtaposition below is string concatenation, including displayed zeros.

```
A = (54)^(2j+1) 99 (4499)^t (45)^(2j+1)
P = (10998900)^h 109989 (98988989)^k 989901 (00989901)^h
B = (43995600)^h 43995665 (98895665)^k 9934 (00659934)^h
N = A·10
V = P·10^4
M = B·10^4
```

All three quotients are literal palindromes. Widths are (8j+4t+7,8j+4t+8,8j+4t+8), respectively. There are exact physical paths (N\xrightarrow{FGFF}f^4(N)), (V\xrightarrow{FF}f^2(V)), and (M\xrightarrow F f(M)), and
[
f^3(N)=f^2(V),\qquad f^4(N)=f^3(V)=f(M).
]
All rows, including the common row, are nonpalindromic.

## All-parameter digit calculation

Let (q) list the raw digit sums from the exterior toward the center. Where the table specifies a half word, the full raw word is that word followed by its reversal (true even width). The full words for the initial odd (N) and its first image are explicitly listed.

| Row | Raw word (full or half as specified) |
| --- | --- |
| (N) | full `[5]9^(4j+1)[13,18](13,8,13,18)^t[13]9^(4j+1)[5]` |
| (f(N)) | full `[11]9^(4j+1)(7,18)^(2t+1)[7]9^(4j+1)[11]` |
| (f^2(N), f(V)) | half `[2,1]9^(4j)[17]16^(2t+1)` |
| (V) | half `[1,0]9^(4j)[18]17^(2t+1)` |
| (M,f^2(V),f^3(N)) | half `[4,3]9^(4j)[15]14^(2t+1)` |

For (10^r) times a palindrome with digits (p_i) indexed from the left, the full raw word is exactly (q_i=p_i+p_{i-r}), with zero extension. Substitution of the displayed three literal quotients proves the rows for (N,V,M): for the lag-four quotients each eight-digit outer repeat produces eight raw nines, and each central repeat adds four ordinary cells of the indicated scalar. The explicit junctions provide the fixed head and center cells, without wraparound.

For the images, normalize the respective full symmetric raw word by ordinary right-to-left decimal carrying from carry zero. In the first row the strict high columns force carry 1, strict low force 0, and each raw nine copies the preceding carry. The first/last five and the first/last eleven fix the head carry, giving the first F and the one G respectively. Carry normalization of the full alternating `(7,18)` repeat (with the trailing `7`) gives the constant 16 ordinary interior cells in the next row, including the true even center. For each remaining even row the center/high tail forces carry1 on both sides; the outer nine stock maintains opposite carries, and the exterior low head forces no overflow. Direct addition of the two emitted digits gives the listed next halves: `[1,0]... [18]17^*` maps to `[2,1]...[17]16^*`, then to `[4,3]...[15]14^*`, then to `[8,7]...[11]10^*`. This calculation is independent of both stock lengths. In particular, the last half is again even and has the same (4j) nines and (2t+1) interior ordinary cells. Equality of raw words implies equality of the literal next integer, explaining both equalities above.

Input numbers end in zero but have nonzero lead, so are nonpalindromic. The first actual G has head11, and its raw alternating interior has strict high18, so its image is not palindrome (the exceptional head11 branch would require only raw zero and eleven). The other image-producing rows have a strict high and head different from11, so their images too are not palindrome. Thus all stated paths consist of genuine safe edges.

## Replay and scope

`node mixed-pal14-rank4.js` checks six independently chosen parameter pairs, quotient palindromicity, complete raw rows, actual numeric equalities, exact clocks and safety (up to 575/576/576 digits). Immutable checker blob `7f378b7442f9f1b78df9b4286b4062a753770732` was independently replayed successfully. This is a mixed rank-four role bridge, not a width-growing component cycle or existence proof. The distinct outer and inner stocks can vary independently, but no second stock translation is established.

## Original Lean 4.19 physical relay

Two independently hash-matched strict compilation and official kernel replay passes:

* `MixedPalRankFourFlat.lean`, blob `2ac12c600accc83f94e9e79b4dd42b82bfce7ea9`: three original complete folded carry walks for the half words V, Y, M, a87, for arbitrary independent natural nine-stock and scalar-stock lengths, with true even matched terminal. Six endpoints use only `propext`.
* `MixedPalRankFourFlatOriginal.lean`, blob `31d07d4747ceb22f1b21b6b3e9bf6d3da930d9b8`: `actual_all` transfers those three paths to every original admissible representative of V; `actual_realized` gives a genuine representative via the exact original physical adapter. Both endpoints use only `propext, Quot.sound`.

Imports are the original `SingletonRelay` and `RunCoverCertificate` dependency closures and the just-listed core module. The Lean scope is the flat carry relay and original realization, not a kernel proof of the literal palindromic rank-four quotient identities or of the separate initial FG from N. No infinite claim.
