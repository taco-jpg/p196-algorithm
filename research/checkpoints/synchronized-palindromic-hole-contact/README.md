# Synchronized palindromic hole contact

This is an exact finite original-decimal reverse-and-add construction, not an all-time orbit or Lychrel existence proof. The internal hole exponent doubles; the factor `10^(2s)-1` is **preserved**, not newly acquired.

## Source and two consecutive steps

Put `Q=10^s`, with `s>=2`, and take `1<=a<=9`. Let the finite binary payload of width `W` start/end with a run of ones. Every zero gap has length `s`; all ones runs have length at least `5s`. The gap starts `q_i` are reflected, namely `q_i+q_(r+1-i)=W-s`. Let

```
S = sum_i 10^q_i
X = 10^W-1
B = a(Q+1)
N0 = B (X-(Q-1)S).
```

Then, with the usual integer decimal digit reversal,

```
N1 = N0 + rev(N0) = 11 Q X - 11 (Q^2-1) S
N2 = N1 + rev(N1) = 11 (Q+9) X - 110 (Q^2-1) S.
```

Both equalities hold for every permitted finite list of gaps and one-run lengths. All three states are nonpalindromic.

## Normalization and proof

Write the positive outer blanket `B(10^W-1)` as the leading block `B-1` followed by the width-W complement of `B-1`. Let `d=digits(B-1)`. Its decimal reversal is

```
B* (10^W-1),   B*=10^d-rev_d(B-1).
```

Here `rev_k` reverses exactly k padded digits. A subtracted hole of size `K` at exponent `q_i` is in the blanket's all-nine interior. Because the one runs are long enough, its padded block of width `d+s` is contained in that interior and disjoint from other holes. Subtraction replaces a nine-block by the digitwise complement of the padded hole number. Reversal therefore replaces the reflected nine-block by the complement of `rev_(d+s)(K)`. The reflected exponent is `W+d-q_i-(d+s)=W-s-q_i`, one of the same gap starts. Consequently the update is exactly

```
B -> B+B*,  K -> K+rev_(d+s)(K).
```

For the first source, `K=B(Q-1)=a(Q^2-1)` and `d=s+1`. Direct reversal of the two-block expansion gives `B*=(11-a)Q-a` and `rev_(2s+1)(K)=(11-a)(Q^2-1)`. Hence `B'=11Q`, `K'=11(Q^2-1)`. On the second clock, `d'=s+2`, `B'^*=99`, and `rev_(2s+2)(K')=99(Q^2-1)`. This gives the stated formulas. The inequalities on run lengths ensure disjoint normalization in both clocks.

The leading/trailing d-digit caps of the outer blanket are untouched by the holes. A palindrome would therefore require `B-1=B*-1`. Initially `B-B*=(2a-11)Q+2a` is nonzero for `s>=2`. After any scalar outer update `B'=B+B* = 2 (mod 9)`, whereas equality `B'=B'^*` would imply `B'=1 (mod 9)`. This excludes palindrome at N1 and N2 as well; no continuation beyond N2 is asserted.

## Exact first-overlap correction

More generally at `d=s+1` let `B=aQ+b`, `0<=b<Q`, and `K=B(Q-1)`. If `b>0`, subtract a from the low s-digit block `b-1`, taking the borrow cyclically if the block underflows. Let k be the length of this borrow chain (k=0 for no borrow, k=s for wrap). Direct digit reversal shows

```
K+rev_(d+s)(K)=(B+B*)(Q-1)+11(10^k-1)10^(s-k).
```

For b=0 the correction is zero. The correction is an exact new negative repunit-minus packet of coefficient 11 at the high end of every identical old hole. At b=a the borrow wraps the whole block, so the internal hole exponent doubles to 2s.

## Factor and block palette

If `W=2sM`, both N0 and N1 are divisible by `Q^2-1`. The quotient of N1 is

```
N1 / (11(Q^2-1)) = Q sum_(j=0)^(M-1) Q^(2j) - S.
```

When gap starts are multiples of s, each base-Q^2 block is Q, Q-1, or 0. The source quotient used the palette a(Q+1), aQ, a. Reflection exchanges even and odd gap starts. A genuine but transient additional gain to 4s can be forced by the gap-count construction below. Recursive eligibility and an all-time nonpal proof remain open.

## Replay

`node replay.js` reproduces 297 factor-valid original BigInt examples through both clocks, including the block palette check. Root independently replayed another 120 factor-valid examples (240 genuine safe steps). The equations and cap argument above justify all parameters; the finite replays are independent checks, not a proof of recurrence. This checkpoint is arithmetic, not a Lean kernel artifact.

## Genuine extra factor gain using variable gap count

Let `Q=10^s`, `R=Q^2`, `K=(R-Q)/2`, `M=8K+5` (odd), and `W=2sM`. Choose the `2K` gaps at exponent coordinates `q/s=6+8i` and their reflected `2M-1-(6+8i)`, for `0<=i<K`. All one runs satisfy the earlier 5s bound. Put a=1. The exact geometric gap sum is

```
S=(Q^6+Q^(8K+11)) (Q^(8K)-1)/(Q^8-1).
```

Modulo `R+1`, the powers Q cycle with period four. The left gaps have residue exponent 2, the right gaps 3, hence `S = -K(1+Q) (mod R+1)`. Since M is odd, `sum R^j = 1 (mod R+1)`. Therefore

```
N1/(11(R-1)) = Q+K(Q+1) = Q(R+1)/2 (mod R+1).
N0/(R-1) = (1+K)(Q+1) (mod R+1).
```

Thus N1 is divisible by `R^2-1=10^(4s)-1`. The source N0 is not: `gcd(Q+1,R+1)=1` and `0<1+K<R+1`. Both are nonpalindromic by the cap argument. This is a genuine new one-step factor gain. It is transient: `N2/(11(R-1)) = 9(1-Q) (mod R+1)`, nonzero for Q>=100 with `gcd(11,R+1)=1`. No repeated rank gain or Lychrel seed follows. Root independently replayed the complete true decimal s=2 example (4,950 reflected gap pairs, W=158,420 digits), verifying source lacks rank4s, target has it, and both nonpal.

## Linear-size residue-pair construction

The preceding explicit count can be compressed from O(Q²) gap pairs to O(s), with actual seed width O(s²). Here gap starts need not be multiples of s. Work modulo C=R+1=10^(2s)+1 and choose W=2s (mod 4s). Then any mirrored gap pair with first start r contributes

```
P_r = 10^r + 10^(s-r) (mod C).
P_(r+2s) = -P_r,  10 P_r - P_(r+1) = 99 · 10^(s-r-1).
```

Negative coefficients in a residue-pair sum are realized by positive pairs translated by 2s modulo 4s. For even s let T=Q, c=50. For odd s let T=Q+6C, c=2. In both cases J=(T-c(Q+1))/99 is an integer because Q is 1 or 10 modulo 99. Expand J in signed decimal monomials. For each 99·10^j use the pair identity with r=s-j-1. This expresses Q modulo C as a sum of at most |c|+11·sumDigits(|J|) <= 50+99(2s+1) positive reflected pairs. Choose their first starts successively in the specified residues modulo 4s, with spacing at least 6s; choose W=2s (mod 4s) large enough that the reflected halves have the same minimum spacing. All one runs are then >=5s. This ensures the exact earlier two-clock identities, N1 gains the factor R+1 beyond R-1, N0 lacks it because N0/(R-1)=1 (mod C) for a=1, and N2 loses it because its quotient residue is 9(1-Q).

`node compressed-factor-gain.js` gives literal original integer replays s=2,...,9 with respectively 105,288,248,508,391,728,534,948 reflected pairs (not an optimized minimum), widths at most 136530 in these tests. All factor gain/loss and N0,N1,N2 nonpal checks pass. Root independently gave another residue-pair construction with eight successful cases. This is still a finite gain/loss, not a repeated rank recurrence.
