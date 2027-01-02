# Controlled periodic pal-amplitude quotient inside the elastic corridor

This extends ElasticCorridorRepick and ElasticCorridorMorphology to a distinct gauge with an arbitrary middle insertion. It does not establish a repeatable dynamical return.

Let s≥3,X=10^s,c=12+2m,m≥0,k=5c+4. The original root is P=10^s(10^(3s)−1)R_(c+1)(X⁵), width ks. The exact seven original clocks and p7 block pattern are those in elastic-corridor-factor-exchange.md. In particular p7=(X³−1)(176X−66)R_(c+1)(X⁵), width ks+3. The literal shared successor has the same cap/units safety proof from ElasticCorridorMorphology.

## Legal gauge

Keep the four upper stock swaps from the earlier construction: even b10,b20 change each offset3..s−1 by +9, odd b3,b13 by −9, with opposite reflected changes. Use the following low marker swaps, all with their reflected compensations (block k−b, offset2−o):

- even o0: b4/14/24 −5, b8/18/28 −1, b10 −1;
- even o2: b4/14/24 +6, b10 +1;
- odd o0: b1/11/21 +5, b3 +4;
- odd o2: b3/13/23 −5, b11 −4.

All changes are legal in the actual mirrored digit pairs. The low marker totals are E0=−19,E2=+19,O0=+19,O2=−19; the aggregate global anti residue is unchanged from the first elastic gauge, so the new representative has exact same literal next and is divisible by X²−1.

The low-half polynomial correction totals are ΔE=−121, ΔO=+121: stock swaps give (−2002,+2002), while marker totals weighted by decimal position give (+1881,−1881). The unmodified signed source polynomial is periodic p_i=[66,−176,0,−66,176]. For Q=(new representative)/(X²−1), q_i=q_(i−2)−p_i. Away from the two finite gauge collars the two period offsets are therefore equal to 55, giving period5 [55,55,55,121,−121] (three reciprocal pal55 stock coefficients and mirrored opposite ±121 pulses; actual degree5c+2≡2 mod5). Both finite exterior collars remain, and cannot be ignored in an all-time claim.

## Exact whole quotient

With the fixed signed coefficient lists below (low-first), the true whole quotient in base X is exactly
```
Q = Qpre ++ ([55,121,-121,55,55] repeated 2m times) ++ Qpost
Qpre  = [-66,171,-66,-267,-836,-333,-660,-333,-593,-509,242,61,242,-373,-528,-439,-352,-439,-285,-615,649,-445,649,121,-122,55,54,55,121,-121,55,55]
Qpost = [55,121,-121,55,-45,55,21,-121,-539,50,-539,-384,-714,-450,-638,-450,-572,-626,-132,-456,-132,-894,-406,-960,-330,-960,-264,-1136,176,-566,176,0]
```
The final padded zero in Qpost is harmless; degree is k−2. The entire coefficient palette is bounded independently of both desired s and m.

## Verification

Lean4.19 exact source aabf41b4465781a7e2fdc3a1ef0355f45d42c382 imports ElasticCorridorMorphology. Six printed endpoints strict local and independent official lean4checker replay using only propext and Quot.sound. The original shared-step, width gain+3, safe repick, SafeComponent.Connected and rank-M2s divisibility results use 64 fixed mirrored shells around identical arbitrary inserted period. The signed polynomial identity whole_quotient is exact for every r=s−3,m≥0: fixed base coefficient identity and fixed flux identity are checked in the kernel, then evaluated and composed by induction on m. No compute cutoff, no native_decide.

Literal checker `verify_periodic_pal_palette.js`: 88 exact cases (s3..24 and c12/14/20/32), 1207580 decimal digits, original seven literal clocks and all endpoint safety, legal reflected digit swaps, true widths and exact shared successor, whole signed quotient identity.

Scope: the starting roots already have a literal M_(3s) factor. This is an explicit safe component containing another source of width+3 and rank-M2s, not a monotone rank theorem. The new gauge changes the signed representation, not the actual post-coalescence physical dynamics. The reciprocal link from another actual source of increasing physical width remains unproved.
