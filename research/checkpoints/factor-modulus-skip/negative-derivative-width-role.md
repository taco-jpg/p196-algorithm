# Negative-derivative unequal-width role and Pal8 finite relay

These are actual decimal reverse-add transitions, not raw-head-only compatibility. They use the original numeric `step`, palindrome predicate, and safe component relation. Lean 4.19 strict checking and official kernel replay were independently performed on the exact blobs listed below.

## Adjacent-width edge

Let (a=2k+1, k\ge2, 2\le r\le a-2), and let (Z) be the palindromic padded 0/9 mask of length (M-1) with a nonempty run list, sufficient zero guards, and run/gap bounds as stated in `NegativeWidthAliasActual.lean`. Set (T=10^k, P=10^a). The two negative derivative representatives are

- (n_s=(21P/100+10^{a-1-r})10^M-(10^r+1)-VTZ), where (V) is a nonzero two-digit repdigit;
- (n_l=(111P/100+10^{a-r})10^M-(10^r+100)-90TZ).

Here the displayed divisions of powers are exact. Their actual widths are (M+a) and (M+a+1); both are nonpalindromes. They have a common literal next value
[
y=121(P/100)10^M-11(10^r-1)-110TZ.
]
This is also nonpalindromic. Thus there is a safe-component edge between two distinct widths, for arbitrary permitted palindromic masks, not a single numerical example.

There is a static reparameterization (y(k,M,Z)=y(k+1,M-2,Z/10)) whenever the guard and division apply. This holds at **fixed physical width** and is not a growth recurrence.

Formal modules:
- [NegativeWidthAlias.lean](NegativeWidthAlias.lean), blob `56a5faa5cf8a1aa73d3799795ce05729ec312091`.
- [NegativeWidthAliasActual.lean](NegativeWidthAliasActual.lean), blob `c539d7531da6143825565c13cc7bded70c56bc73`.

## Separate even-precision Pal8 relay

Use (k\ge2, a=2k+2, r=3, R=10^{2k-2}, T=10^k, Z=10^j(10^h-1), M=2j+h+1), with the true separation bounds (j\ge2k+3, h\ge k+5). The two source triples ((A/R,B,C/T)=(2101,1001,201),(11110,1100,99)), interpreted as (A10^M-B-CZ), have a common actual next. Its exact successive cap triples are

| age relative to common next | A/R | B | C/T |
|---:|---:|---:|---:|
| 0 | 12100 | 10989 | 1199 |
| 1 | 23199 | 11968 | 2288 |
| 2 | 46288 | 22836 | 4466 |
| 3 | 92466 | 44572 | 8822 |
| 4 | 174922 | 88143 | 17534 |
| 5 | 933042 | 958672 | 83963 |

The original numeric reversal is proved through the normalized negative-mask recurrence, with true widths and safety, not just independently stipulated cap arithmetic.

Formal module: [NegativePal8Relay.lean](NegativePal8Relay.lean), exact root-verified blob `b660d0074095db7f78c185a4a7705d378af95ccb`.

## Limit

The adjacent-width edge and finite relay are positive exact component paths. Neither provides a parameter-changing return to its source family. No infinite component or Lychrel seed follows from them alone.
