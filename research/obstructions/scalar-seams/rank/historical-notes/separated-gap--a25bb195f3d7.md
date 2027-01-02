# Conditional separated two-cap scalar gap debt

This is an all-width exclusion of a specified separated scalar
representation, not of scalar mask contact, arbitrary multi-cap
representations, or decimal Lychrel existence.

Let W=10^b A, where A=a·10^r+B, a>0, B signed nonzero, both a and B
have nonzero units, h is the padded high-cap precision, ℓ is the true
digit width of |B|, a<10^h, and the separated gap r−ℓ≥0. The normalized
scalar precision is Δ=r+h. We require that the padded map and rank
reembedding stay in this same separated representation at each clock.
Set Q=10^h, H=max(h,ℓ). Factoring the signed result of
(A+R_Δ(A−1)−10^Δ) at the new scale (10^{r+h−H}) gives:
- B>0: high (a10^{H−h}+R_H(B−1)−10^H),
  low (B+R_h(a));
- B<0: high (a10^{H−h}−R_H(|B|)),
  low (B−10^h+R_h(a−1)).

The magnitude flips both signs if the signed result is negative;
since the caps remain separated, the leading coefficient determines
the sign. These formulas use literal padded reversal. For B<0, the
borrowed decomposition of A−1 is (a−1)10^r+(10^r−1−|B|), whose low
part is the digit complement of |B| in r places. For B>0 the
decomposition is a10^r+(B−1). No overlapping-cap identity is asserted.

Let w be the true width of the new low cap before stripping powers
of ten. Let e be its trailing rank gain and j that of the high cap,
both nonnegative; a nonzero high cap is assumed. Strip e from the
whole scalar, and strip j from the high coefficient by moving its
scale. For original physical growth bit g∈{0,1}, exact bookkeeping is

    gap' = gap + min(h,ℓ) + j − w
    h' = max(h,ℓ) + g − e − j
    ℓ' = w − e.

The low magnitude strictly exceeds |B| in either branch. Moreover
R_h(a) has width h (a units nonzero), and
10^h−R_h(a−1) has width h because a−1's units are at most 8.
Thus w≥H. If h≠ℓ, the high signed coefficient has nonzero units:
one summand has padded trailing zeros and the other is a unit.
So j=0. If j>0, h=ℓ. In the positive-B branch, units cancellation
requires a.units+B.leading=10, hence B+R_h(a)≥10^h. In the negative-B
branch it requires a.units=|B|.leading; R_h(a−1) has leading digit
one smaller than |B|, hence |B|+10^h−R_h(a−1)>10^h.
Therefore j>0 implies w≥H+1. These are necessary conditions only.

## Potential

Define (P=gap−|h−ℓ|), and D=w−H≥0. The exact change is
[
P'−P=j−D−|g−D−j|.
]
For j=0 this is ≤−g. For j>0, D≥1 and g≤1, so the change is
g−2D≤−g. Along any valid infinite separated path, P≥0: if h=ℓ
this is gap≥0; if unequal, j=0 and the next nonnegative gap is at most
gap−|h−ℓ|. Hence cumulative physical growth is bounded by the finite
initial potential. This contradicts the original
`DecimalWidthGrowth.width_lower_bound`
which forces unbounded decimal physical width.

The Lean proof defines the precise necessary arithmetic edge, proves
`edge_pay`, nonnegativity, cumulative growth bound, and the
`no_original_width` contradiction using the original folded width
theorem with an explicit physical width-calendar equality hypothesis.
The separated coefficient/reversal adapter above is the analytic
proof of the edge assumptions; no converse, no whole-cap adapter
kernel theorem, and no contact exclusion are claimed.

Verified exact Lean source `89053547e6110a505141911ab1581efa71d40276`
strict Lean 4.19.0 warningAsError and official lean4checker passed;
all five endpoints use only [propext, Quot.sound].
