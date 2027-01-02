# Square component half-rank palindromic lag source

Let (s\ge3), (X=10^s), and (K(a,b)=(10^a-1)(10^b-1)).
The original square (K(2s,2s)) has a verified safe fifth iterate

[
Y=(X^2-1)(88X^2/10+22).
]

Here is an exact literal palindromic factor of smaller minus rank:

[
P=(X-1)(88X^2/10+22),
]

whose digits are

`87` `9^(s-2)` `12` `0^(s-3)` `21` `9^(s-2)` `78`.

Thus (P) has true width (3s+1), and (XP) has true width (4s+1), nonzero leading digit and trailing zeros. Its true reversal is exactly (P); therefore

[
f(XP)=(X+1)P=Y=f^5(K(2s,2s)).
]

Both the source (XP) and every required square iterate are nonpalindromic. The original safe-component link follows by the common next of (XP) and the fourth square iterate (whose safe finite path is supplied by `ScaledAdjacentDiagonal.lean`).

The adjacent `SquareHalfRankPal.lean` exact blob `7c12a7e36e019b26e7efef71f0d3baa137230cb4` passed independent strict Lean 4.19 and the official kernel checker (six printed endpoints, only standard axioms). All literal width, palindrome, reversal, numeric factor and component statements are checked.

**Scope:** This acquires a smaller literal minus factor (10^s-1) in the existing larger square component. It does not establish a component connection to (K(s,s)), nor an unbounded component across different (s). An independent rank-s canonical reciprocal is still missing.
