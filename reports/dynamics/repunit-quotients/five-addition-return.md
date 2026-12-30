# X07: a uniform five-addition return

**LEAN-VERIFIED** for the return identity and all six nonpalindromicity statements. **PAPER PROOF** for minimality of this family’s return time.

 Let `S(N)=N+reverse10(N)`, let `n>=0`, put `x=10^n`, `H=100000*x`, and set

`N0=(H-1)*(90000*x-52)`.

Then the first palindrome-free return to a guarded X07 exponent greater than `h=n+5` occurs after exactly five additions, and is

`S^5(N0)=(10*H-1)*(110000*x)`.

This is an exact one-time return from exponent `h` to `h+1`. It supplies no indefinitely repeatable mechanism.

## Exact words

Concatenation below is literal decimal concatenation; `9^[r]` and `0^[r]` mean runs of digits, not powers. Every run length is nonnegative.

| i | Decimal word for Ni | Exact value |
|---|---|---|
| 0 | `8 9^[n+2] 471 0^[n+2] 52` | `(H-1)*(90000*x-52)` |
| 1 | `114 9^[n+1] 4885 0^[n+1] 50` | `(H-1)*(115000*x-50)` |
| 2 | `165 0^[n] 53734 9^[n] 461` | `(H-1)*(165000*x+539)` |
| 3 | `32 9^[n+2] 747 0^[n+2] 22` | `(H-1)*(330000*x-22)` |
| 4 | `55 0^[n+2] 494 9^[n+2] 45` | `(H-1)*(550000*x+55)` |
| 5 | `10 9^[n+4] 89 0^[n+4]` | `(10*H-1)*(110000*x)` |

To evaluate any displayed word, use `value(uv)=value(u)*10^len(v)+value(v)` and `value(9^[r])=10^r-1`. Applying those same identities to the reversed words gives the following exact reversal values:

| i | reverse10(Ni) |
|---|---|
| 0 | `(H-1)*(25000*x+2)` |
| 1 | `(H-1)*(50000*x+589)` |
| 2 | `(H-1)*(165000*x-561)` |
| 3 | `(H-1)*(220000*x+77)` |
| 4 | `55000000000*x^2-5060000*x+55` |

Adding each row to its source gives the next row identically as a polynomial in `x`. These identities prove the result for every `n>=0`; they are not interpolation or finite-width extrapolation. Leading zeroes in reversed words have no effect on their integer values.

## Guards and nonpalindromes

The source quotient `90000*x-52` lies strictly between zero and `H`. Since `x=10^n=1 (mod9)`, its residue is 2 modulo 9. The first quotient after addition is `115000*x-50>H`, so the first addition is an exit from this guard. The endpoint quotient `110000*x` is positive, less than `10*H`, and is also 2 modulo 9.

The words at indices 0, 1, 3, and 5 have unequal first and last digits. At index 2 their third digits from the two ends are 5 and 4. At index 4 their second digits from the two ends are 5 and 4. Thus every word at indices 0 through 5 is nonpalindromic.

## No earlier larger guarded exponent

A guarded representation `(10^k-1)*Q`, with `Q=2 (mod9)`, `0<Q<10^k`, and `m=digits(Q)`, has decimal form

`[Q-1]_m ++ 9^[k-m] ++ complement9([Q-1]_m)`.

Its length is `k+m`. Every intermediate word N1 through N4 has length `2h+1`. If its guarded exponent were `k>h`, then `k-m=2k-(2h+1)>=1`, so its central digit would have to be 9. The central digits of N1, N2, and N3 are 8, 7, and 4, respectively, so none can return.

The word N4 has central three digits 494, so a larger guarded exponent must have exactly one central nine; hence `k=h+1` and `m=h`. Its first h digits have value `11H/20+4`, while its last h digits have value `H/2-55`. Their sum is `21H/20-51`, which differs from `H-1` by `H/20-50>0` because `H>=100000`. Therefore these two blocks are not digitwise nine-complements, ruling out N4 as well.

## Reproduction and formal endpoints

Run `python3 calculation/bands/complementary-piston/five-return/five_bridge_symbolic.py`. It represents the six literal decimal words as exact polynomials in an indeterminate x using the concatenation identities above, reverses each word, and checks all six values and all five transition identities. It does not import repository arithmetic. The script uses SymPy for exact polynomial expansion, The corresponding unrestricted-width identity and nonpalindromicity proof are in `lean/P196/Dynamics/RepunitQuotients/FiveStepReturn/Basic.lean`.

The registered endpoints are `X07FiveReturn.return_all_h`, `X07FiveReturn.return_all_h_nonpal`, `X07FiveReturn.seed_formula`, and `X07FiveReturn.endpoint_formula`; registration: `lean/registry.d/dynamics/repunit-quotients/five-step-return/RepunitQuotientFiveStepReturn.json`. The module imports the existing canonical decimal semantics in `P196.Bands.MultiCounterJunction.Step`.

The result was recovered from the completed December 21 checkpoint; this publication does not claim a second discovery. Its endpoint coincides with the existing three-addition landing family in `reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md`. The remaining problem is an indefinitely composable return.
