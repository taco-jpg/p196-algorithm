# Whole-integer guarded decimal FFFGG recurrence

**Verified conditional reduction, not a decimal Lychrel existence proof.**

For an integer H padded to m decimal positions, put X=10^m and let R denote exact m-place reversal (including zero padding). Define

- A=H+R(H)
- B=A+R(A)
- V=B−X
- Y=V+R(V)+1
- D=Y+R(Y)+1
- δ=floor(D/X), E=D mod X
- H'= (5+δ)X+E+10R(E)+6+δ, padded to m+2 places.

The guard is H<X, A<X, X≤B, Y<X. These imply δ∈{0,1}. The corresponding actual decimal number is the concatenation `1 04 H 040`. Define the middle coefficients of width m+4:

```
K = 04 H 04
S = 44 A 44
T = 89 V 88
F = 77 Y 86
W = (45+δ) E 63
```

All displayed boundary blocks are two digits, including leading zero padding. The five ordinary original reverse-and-add clocks are

```
1 K 0  -> 1 S 1 -> 2 T 2 -> 5 F 4 -> 1 0 W 9 -> 1 04 H' 040 .
```

The actual lengths increase only on the last two clocks. The first row, third row, fourth row, fifth row, and next checkpoint are nonpalindromic by explicit unequal endpoint/near-endpoint digits. The second row is nonpalindromic under A≠R(A).

Main result: `Fusion196.WholeGGFFF.existence_of_H_path` states that one sequence of finite H values, satisfying the exact guard, A≠R(A), and the update H' at every padded width m+2t, proves the original `Lychrel196.DecimalLychrelExistence`. The Lean module directly uses the repository's original step, orbit, Palindrome, and existence definitions. No such infinite H path is constructed.

Independent root verification:
- Exact source blob 1f5bfa43208aea6e971c7fd3cb189e5eb12b8198.
- Existing padded-reversal dependency blob 0456b58beeaeb230fc9aafdb5a2828b7c915a956.
- Strict Lean 4.19.0 and official lean4checker both exit 0.
- Endpoints five_steps, whole_return, existence_of_H_path; only standard propext and Quot.sound axioms.
