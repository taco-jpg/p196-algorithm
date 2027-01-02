# Fixed multiplier of decimal binary words cannot remain closed

## Statement (original reverse-and-add, all widths)

Let `rev(n)` be ordinary decimal reversal, with leading zeroes of the reversed
word discarded, and let `f(n)=n+rev(n)`. Fix any positive integer \(c\).
Call a positive integer \(B\) *decimal-binary* if every digit in its ordinary
decimal expansion is 0 or 1. Set
\[
\mathcal B_c=\{cB:B>0\text{ decimal-binary}\}.
\]
There is no positive \(N\) for which
\(N,f(N),f^2(N),f^3(N)\) all lie in \(\mathcal B_c\).
Equivalently, at most **two consecutive actual edges** can remain inside
this class. This does not require palindrome exclusion, and in particular
excludes an inductive all-time family with one fixed scalar \(c\) and an
arbitrary evolving decimal-binary mask. It does not exclude variable scalar
families, and does not show that any seed eventually becomes a palindrome.

## Exact integer leading-digit envelope

For a positive integer \(x\), let \(w(x)\) be its actual decimal width and
\(h(x)=\lfloor x/10^{w(x)-1}\rfloor\) its leading digit. Put
\[
P=10^{w(c)-1},\qquad Q=10^{w(B)-1}.
\]
Since \(B\) is decimal-binary and has leading digit 1,
\[
P\le c<10P,\qquad Q\le B\le (10Q-1)/9<10Q/9.
\]
(The middle fraction is an integer.) Consequently \(N=cB\) satisfies
\[
cQ\le N<10cQ/9.
\]
There are two cases depending only on the fixed scalar.

* If \(c\le9P\), then \(PQ\le N<10PQ\). Thus its genuine width is
  \(w(c)+w(B)-1\), and its leading digit is \(\lfloor N/(PQ)\rfloor\).
  With \(a=\lfloor c/P\rfloor\), we have
  \[
  a\le N/(PQ)<c/P+c/(9P)<a+2.
  \]
  The last strict inequality follows from \(c/P<a+1\) and \(c/(9P)\le1\).
  Therefore \(h(N)\in\{a,a+1\}\cap\{1,\ldots,9\}\), a singleton or
  two adjacent decimal digits.
* If \(9P<c<10P\), then \(9PQ<N<100PQ/9<20PQ\). If \(N<10PQ\),
  its leading digit is 9. Otherwise its genuine width is one larger and
  its leading digit is 1. Thus \(h(N)\in\{9,1\}\).

These statements include arbitrary trailing zeros of \(B\); no fixed
width or padding convention is used for reversal. The rational inequalities
are merely abbreviated integer inequalities after multiplying by the positive
denominators 9, P and Q.

## Exact units transition

Let \(d=c\bmod10\). For every \(N=cB\in\mathcal B_c\), its units digit
\(u=N\bmod10\) belongs to \(\{0,d\}\).
Ordinary decimal reversal has units digit \(h(N)\), even when \(N\) has
trailing zeros. Hence
\[
f(N)\bmod10=(u+h(N))\bmod10.
\]
If \(d=0\), no successor can belong to \(\mathcal B_c\), since
\(h(N)\in\{1,\ldots,9\}\).
Suppose \(d\ne0\). A valid edge inside the class must toggle units:

* units 0 forces leading digit \(d\) and next units \(d\);
* units \(d\) forces leading digit \(10-d\) and next units 0.

Indeed, a nonzero leading digit cannot preserve the units class, so the
only other permitted residue must occur; in the second case
\(2\le d+h(N)\le18\) and divisibility by 10 forces sum exactly 10.

Two consecutive valid edges therefore require both leading digits \(d\)
and \(10-d\) to belong to the fixed leading-digit envelope.

## Exhaustive arithmetic cases (not a finite-width search)

For the adjacent-digit envelope, the difference
\(|d-(10-d)|=2|d-5|\) can be at most 1 only when \(d=5\).
Thus all other units residues admit at most one valid edge. When \(d=5\),
any valid edge from units 5 must also have leading digit 5. Such an input
of actual width \(L\) has \(N\ge5\cdot10^{L-1}\) and
\(rev(N)\ge5\cdot10^{L-1}\), since its units digit is nonzero. Consequently
\(f(N)\ge10^L\); also \(f(N)<2\cdot10^L\).
Its new leading digit is 1. The adjacent-digit envelope containing 5
cannot contain 1, so this edge does not remain in the class. Therefore
there cannot even be two valid edges for this case.

For the wrapping envelope \(\{9,1\}\), two valid edges are possible only
if \(d=1\) or \(d=9\).

* If \(d=1\), a valid edge from units 0 must start at leading 1.
  Let \(X=10^{L-1}\) for the actual input width. Then
  \(X\le N<2X\) and \(rev(N)<X\), the latter because the final decimal
  digit is 0. Thus the result stays at width \(L\) with leading digit
  at most 2. If it belongs to the class, it has leading 1, units 1;
  the next edge cannot remain in the class because units 1 requires
  leading 9. A valid edge from units 1 must start at leading 9, and
  leading plus units is 10. Its true growth has leading 1, units 0,
  the preceding case. Therefore there are at most two valid edges.
* If \(d=9\), a valid edge from units 9 must start at leading 1.
  Again leading plus units is 10, so true growth gives leading 1,
  units 0. That state cannot have another valid edge, since units 0
  requires leading 9. From units 0, a valid edge gives units 9, and
  either it cannot continue or it is the just-treated case. There are
  at most two valid edges.

This proves the theorem for every positive fixed multiplier and every
actual width, without a search. In every growth assertion the original
canonical reverse-and-add is used: if the leading digit and nonzero units
digit sum to 10, both numbers have width L, their leading contributions
sum to \(10^L\), and their sum is less than \(2\cdot10^L\), so its
genuine width is L+1 and its leading digit is exactly 1.

## Sharpness and verification scope

Take \(c=99\), \(B=10\). The original safe chain is
\[
990\longmapsto1089\longmapsto10890\longmapsto20691.
\]
The first three quotients by 99 are 10, 11, 110, respectively, and the
last quotient is 209, not decimal-binary. All four displayed numbers are
nonpalindromic. This shows the bound of two valid edges is tight.

The adjacent-width binary-99 gap contact \(f(99B)=99(10B-Z)\) for
palindromic B with all 1-runs of length at least two (Z marks singleton
zero gaps) motivated this obstruction; that separate local identity is
not needed for the result here. The all-width binary-99 special case was
also previously proved in the two-ends research lane using exact lag-two
borrow normalization. The current argument generalizes to every positive
fixed integer multiplier. The accompanying checker supplies finite literal sanity examples only.

## Lean 4.19.0 verification

`FixedMultiplierBinary.lean` formalizes the all-parameter theorem against the
repository's original `Lychrel196.step`, `DecimalDigits.Canonical`, and
reversal arithmetic. It defines `Binary` by genuine canonical decimal digits
bounded by 1, and `Class c n` by equality to \(cB\) with such a positive binary
word. The theorem `FixedMultiplierBinary.no_three_edges` is the exact
four-state statement above, and `FixedMultiplierBinary.not_closed` is the
corollary that no nonempty such fixed-scalar class is forward closed.

The exact source compiled with `warningAsError` in Lean 4.19.0 and passed
independent official Lean kernel replay. Both endpoints report only
`propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, or
`native_decide` occurs in the proof. Immutable source blob:
`f2f21e73a23762b4da5e36114cb0a944a9fe3b90`.
