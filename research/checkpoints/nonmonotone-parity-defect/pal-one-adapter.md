# Actual asymmetric support-shift to a literal Pal1 quotient

**Finite safe-component relation only. No recurrence or decimal Lychrel existence is claimed.**

Use parameters (u=a+4), (i=a+b+9), (m=2a+2b+2c+26), (j=m-1-i), (v=m+1-u), with (a,b,c\in\mathbb N). This covers the opposite-orientation defect relay's guards (even (m,u), odd (i\ge u+5), (i<m/2-3)), and the adapter itself has no restriction on the parity of (u,i). Write (x=10).

The exact six-anchor numeral obtained by the support-shift repicks is
[
N=1177x^m-187x^v+33x^u-1320-7887x^i+16896x^j.
]
Its true width is (m+4). In MSD-first normalized block notation, with (g=j-i=2c+7), it is
[
1176\,9^{u-4}\,813\,0^{i-u-3}\,16895\,9^{g-4}\,2113\,0^{i-u-2}\,32\,9^{u-4}\,8680 .
]
The exact folded ordinary-pair word is
[
[1,9,13,14]18^{u-4}[10,4,3]0^{i-u-3}[4,7,9,11,14]18^{m/2-i-3}.
]
There is no unmatched center (width even).

Let (P) be the literal odd-length palindrome obtained by reflecting the half
[
185\,9^{u-3}\,13\,0^{i-u-2}\,4365\,9^{m/2-i-2}
]
and omitting the repeated central 9. It has width (m+3). Then
[
f(N)=11P=f(10P).
]
Both actual sources and the common next are nonpalindromic: the source (N) starts 1 and ends 0, (10P) starts 1 and ends 0, and the common next starts 2 and ends 1. Both source widths, and the common next width, are (m+4). The original same-width numeric equality theorem gives equality of **all** actual folded columns, not just a formal polynomial alias.

The new Pal1 quotient is an exact reembedding of the verified support-shift endpoint into a different literal source role. It does not itself establish that the preceding opposite-orientation row has another safe route into this role at a larger parameter, or that this Pal1 source regenerates. In particular its natural next fixed FFFG Pal-quotient renewal fails at a marker; no later ordinary horizon is asserted. A distinct repaired overlap family has a near-matching Pal1 quotient with a central hole, but the unmodified pure-9 terminal stock here does not give that connection. 

## Verification

`ParityDefectPalOne.lean` exact source blob `d4e9806d05a79338903642dec1f00f4535c4cb22`. It uses original `Lychrel196.step`, `reverse10`, `Palindrome`, `SafeComponent.Connected`, `DecimalDigits`, and the unchanged original same-width pair-sums theorem, with dependencies `CompressedRankBridge` and `P196.Foundations.SafeComponent`. Strict Lean 4.19.0 and independent official kernel replay passed all 12 printed endpoints with standard axioms only (propext, Quot.sound, and Classical.choice where printed). The block normalization proof includes `source_balance`, `full_geometry`, `P_pal`, `N_step`, `alias`, `samefold`, the three safety lemmas and `component`. No `sorry`, `admit`, or `native_decide`.
