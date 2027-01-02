# Whole-integer guarded decimal GFFF recurrence

**Conditional reduction only; no infinite K path established.**

For K padded to m decimal places, set Q=10^m and R equal exact m-place reversal. Define

- S=K+R(K), requiring S<Q.
- T=S+R(S), requiring Q≤T.
- V=T−Q.
- U=V+R(V), requiring U<Q.
- K'=U+R(U)+1, padded to m+1 places.

The actual original decimal trajectory is
```
1 K 0 -> 1 S 1 -> 3 V 2 -> 5 U 5 -> 1 K' 0 .
```
The first three clocks preserve width; the last increases it. Safety of every row before the next checkpoint follows from S≠R(S) and U≠R(U), since the other two rows have unequal leading and trailing digits.

`Fusion196.WholeGFFF.existence_of_K_path` proves the original `Lychrel196.DecimalLychrelExistence` if one finite K is followed by the update indefinitely with these three guards and two nonpalindrome conditions at widths m+t.

Exact source blob 6d09b6b55c486929a90a5c4de21eb5628814eea8. Independently checked strict Lean 4.19.0 and official lean4checker exit0. Endpoints return_block and existence_of_K_path use only propext and Quot.sound. Imports the independently verified WholeGGFFF arithmetic adapters.

No all-time claim is made.
