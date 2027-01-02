# Arbitrary mirrored-run derivative amplitude reset

This is an exact, finite, safe common-future role at the same physical width. It is not a recursive rank renewal, nor a proof of decimal Lychrel existence.

Let x=10, j>=3, S a nonzero padded palindrome of binary digits of length m-1, having exactly j zeros at both ends and nonempty runs and interior gaps of length at least four. Set p=m+1-j. The derivative-source progression of the companion result reaches

    N4 = 22 x^(m+1) - 121 x^p + 30393 S - 11 x^j - 88.

A new literal safe representative is

    N4* = 22 x^(m+1) - 142 x^p + 59400 S + x^j - 88.

Both have true width m+3 and precisely identical folded raw sums, including the true center. Consequently their original reverse-add next values are exactly equal. The shared next is

    N5 = 44 x^(m+1) - 242 x^p + 59796 S - 22 x^j - 176.

The exact reversal of N4* is

    22 x^(m+1) - 100 x^p + 396 S - 23 x^j - 88.

Thus the new representative writes its inner term as
66(x-1)(100S), and its reversed representative writes it as 44(x-1)S, with the displayed signed caps. The change in nominal mask width does not change the physical width, so this alone supplies no rank drift.

## Exact ordinary block proof

A run of h>=4 binary ones, starting at i, contributes 9 C S = C(x^h-1)x^i on that run. The low-first decimal blocks are the c=4 digit complement of C-1, a run of 9 digits of length h-4, and the four-digit C-1. The residual gap length is its original length minus four. For C=3377 and C*=6600 respectively the ordinary low/high four-digit blocks are 6623/3376 and 3400/6599. These pair identically under true padded reversal:

    6623 + R4(3376) = 3400 + R4(6599)
    3376 + R4(6623) = 6599 + R4(3400).

The first/last special low/high blocks, after the exact cap interaction, are respectively 6611/1276 and 3400/2399. Again both pair equations are exact:

    6611 + R4(1276) = 3400 + R4(2399)
    1276 + R4(6611) = 2399 + R4(3400).

On the new representative the low borrow from -88 is canceled by +x^j, while the high top two digits 65 of C*-1 combine with -142 to give the cap ending23. This is the same physical partition as the old representative's special cap ending12; every residual zero/nine stock is unchanged. The shared outermost low block is x^j-88; the shared high block is 22x^(j-2)-1, its padded reversal. Both are genuine canonical j-digit blocks. The two special low/high reversed values differ (6611 != R4(1276), 3400 != R4(2399)), proving both full numbers nonpalindromic. There is no tacit removal of a center digit.

The Lean module uses arbitrary nested mirrored run/gap shapes (single, double, and surrounding pair), original padded reversal only where a proved true full width permits it, and the repository's original step and Palindrome. Its exact numerical adapters N4_balance and N4star_balance identify the constructed blocks with the formulas above using S9=9S and additive balances (thus no unsafe natural-number subtraction normalization). Independent strict Lean 4.19.0 warnings-as-errors and official lean4checker replay succeeded on exact blob f9154f3886b0da1518265bacefc51fa9c5b22ffd. All endpoint axioms are standard; no sorry, admit, or native_decide. The standalone BigInt regression independently checks 300 literal masks with 1–5 runs, 20,005 actual mirrored columns, both widths and safety, exact common next, and exact new reversal.

The scope is exactly the c6600 representative. A direct repick of arbitrary two-digit repdigit amplitudes on the reversed representative is NOT licensed: the mirror offset for its inner two-digit cap is two decimals, so the reversal coefficient is multiplied by 100. No such variant is used here.
