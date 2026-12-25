# Conditional 13/5/9 ancestry: the NG incoming branch

Status: complete Lean source draft, exact Git readbacks, author static review 和 bounded arithmetic checks PASS. Independent source review 和 native compilation/replay/axiom auditing remain pending. No accepted proof was rebuilt or replayed.

## Exact result

The main theorem is `thirteen_five_nine_nongrowth_ancestry_entry`, with all 24 explicit arguments retained in the imported audit.

Its rows 和 widths are r:R, h:H, q:Q, a:A. All four rows are admissible. All three complete physical joins 和 exact next-width equations r -> h -> q -> a are supplied. The only incoming clock premise is qNG. A >= 5, 和 the actual nextColumns(a,A) head is 13,5,9 with fourth coefficient 9 or14.

The conclusion retains the entire accepted `ThirteenFiveNinePredecessorEntry a A`, the complete new q profile, 和 the complete new h growing profile. It forces the actual clock sequence rNG/hG/qNG/aNG, with R=H, A=Q, Q=H+1. Only the correlated ninth alternative survives:
- nextColumns(a,A,3)=9, a3=9, q3=4;
- carry(a,4)=1, carry(a,A-4)=0;
- carry(q,4)=0, carry(q,Q-4)=1.

The theorem supplies no row existence, no orbit membership, no time threshold, 和 no arbitrary fixed-word assumption. A real orbit application must supply the actual three predecessor edges. If a is the accepted row at time k-2, these are q at k-3, h at k-4, 和 r at k-5; this source does not construct or assert those identifications.

## Derivation with exact rows

1. The accepted 5d74 theorem is reused for the complete a entry. Its three alternatives are a3=6 with output14, a3=4 with output9, 和 a3=9 with output9.
2. Actual nongrowth cells for q -> a give q0,q1,q2=3,6,7, all four low cuts0, the first three reflected cuts0, 和 the respective correlated fourth cases:
   a3=6 -> q3=3/reflected cut0;
   a3=4 -> q3=2/reflected cut0;
   a3=9 -> q3=4/reflected cut1.
3. If h were nongrowing, the actual h -> q head3,6 would force h0,h1=1,13. The supplied extra r -> h edge is then impossible: nongrowth cannot produce positive outer1, while growing outer1 has source coefficient10 和 produces second coefficient at most10. This uses accepted Foundation general identities specialized locally; no accepted public exact [1,13] endpoint was found by root, CG, or this agent. The accepted SmallIncoming [1,3,13] endpoint does not apply.
4. Therefore hG. The exact overflow-outer identity gives h0=12. The same supplied r -> h edge now forces rNG, because a growing source cannot emit outer12.
5. Actual growing cells for head3,6,7 yield h1 in the correlated 3/12 alternatives 和 h2 in the correlated 4/13 alternatives. The fourth output is at least3, excluding q3=2 和 hence a3=4.
6. If q3=3, the actual cells force h2=13, h3=9, low h cut4=1, reflected h cuts H-3 和 H-4 both0. The retained q profile supplies carry(q,Q-4)=0. These actual cuts initiate the nine trap below. It excludes a3=6, leaving only a3=9.

## Uniform nine-trap soundness bridge

At a cut i, the invariant is:
```
h(i-1)=9
carry h i=1
carry h(H-i)=0
carry q(Q-i)=0
Q=H+1
```

For 4 <= i < H, the SAME full h -> q join 和 accepted growing emission give
q i = (h i+1)%10+9.
The actual reflected q carry equation with current carry0 forces q i=9 和 the next reflected q carry0. The actual reflected h carry equation forces h i <=9. Together they force h i=9, next low h carry1, 和 next reflected h carry0.

The Lean proof inducts from cut4 to cutH, then uses h(H-1)=9 against admissibility symmetry 和 h0=12. This handles H=4 through the induction base; H=5 also lies in the same proof. There is no assumed future output suffix 和 no whole-word enumeration. The one-step bounded check contains exactly one surviving transition among 76 candidate triples; it supports the source review, while the Lean argument is symbolic 和 uniform in H.

## Why the extra r -> h edge cannot be omitted

The source contains an explicit width10 NG -> NG -> NG control:
```
h = [1,13,3,1,13,13,1,3,13,1]
q = [3,6,7,3,7,7,3,7,6,3]
a = [6,12,14,6,14,14,6,14,12,6]
nextColumns(a) = [13,5,9,14,9,9,14,9,5,13]
```

All three admissibility predicates, all three clocks 和 widths, both full finite joins, the accepted a entry, 和 the new q entry are proved in the draft's fourth public endpoint. No earlier row is supplied. The control has no actual196 occurrence claim 和 is not a model of the complete F8/gap7 geometry.

A separate single failed direct candidate is archived only as exploratory arithmetic in the data record. It has a3=7 和 output fourth15, so it is outside the retained entry. It is not a claimed countermodel or Lean-established result.

## Source dependency 和 verification boundary

Direct import: accepted ZeroGapThirteenFiveNinePredecessor, source5d74f76355ca5113a91bd49bfcc6f14de0c0db7d, original run51775428889, accepted keya8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237. Its genuine custody map is a03820e650d3929f4eebb12d6a7e1930247111a5.
Only transitive import: accepted Foundation8a865176625283648a8a20dd2411ed77670eb0a2.
Actual old import closure:2.

No import of private/native-pending 16ec helpers or pending incoming-clock8f919 is made. The latter's separate growing-q result may be combined after appropriate acceptance, but such a combined actual-orbit claim is not part of this source.

Four public endpoints have full unspecialized explicit argument counts9,8,24,0, total41. The main output has14 top-level conjuncts; the literal control has18. The imported audit checks every complete public type 和 requests all four axiom reports. The source has no sorry, admit, user-declared axiom, native_decide, unsafe code, or external unchecked proof dependency. The only finite kernel certificates are small literal width10 checks; the general results use accepted carry identities, omega, 和 induction.

Author verification consists of24 static checks 和31 bounded arithmetic assertions. Source acceptance is still pending; these checks do not constitute Lean compilation or official proof replay.

## Immutable artifacts

- Complete source: fd2e63b2c6d03794907a079d84acdbf106d2a542
- Complete public API 和 definitions: 09441a915932daf7434f9767b5e59e2ed646ea4c
- Full imported audit: a2caed9556d46de5c5c9d85cb5c74d4a28d4af7e
- Reproducible fixed scalar/row verifier: a721dc17926469275d8245bd66dc2675e231110c
- Complete actual finite data 和 exploratory failed candidate: 794215e84c5354cd79ff364342cdeba795dd820d
- Author source review: 51e039fe4535d0da404fc53dde2cb8754f51aa93

All artifacts are saved as actual Git blobs 和 were read back exactly. Current native gates, controllers, refs, accepted ledgers, original logs, 和 binary/runtime payloads were untouched.
