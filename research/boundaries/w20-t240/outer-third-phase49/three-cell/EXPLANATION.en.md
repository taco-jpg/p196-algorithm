> **English reading copy.** This is a translated presentation of [the preserved source](EXPLANATION.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Three-cell phase49 obstruction
Status: LEAN-VERIFIED three-cell statement. Exact source aaab426de4f383290b624764ef166af89de76c98 passed gate51571293540/job159390388944: two fresh official kernel replays and two endpoint audits. The original accepted receipt is retained at reports/research/W20ScalarT240OuterThird49/verification.json. This paper explanation is supplemental; acceptance comes from the exact Lean declarations and replay.

For an original cap of width>=3, fix b in{0,80,160} and assume the actual
phase49+b prefix is[10,6,2]. All carries below are actual binary suffix exits;
unknown rows at different offsets are not identified.

The first two edges give[0,13,4+c], then[6,4,8+c]. If c=1, accepted
OuterThird51.caps_outer_third_ne_nine contradicts the third coefficient9.

For c=0, the next two prefixes are[13,8,16+A] and [12,15+A], where A is
the actual inlet at51+b. With the actual binary inlet B at53+b and D=2A+B,
the next two prefixes are[5,11+D] and [7,7+D]. Here0<=D<=3.

Let C be the actual high inlet at55+b. The known next head14 forces
(7+D+C)/10=0. Therefore the phase56+b second coefficient is
\[
E=14+2D+C,\qquad 14\le E\le18.
\]
At moving56+b, head14 sends low carry1 into E; E sends high carry1 back.
The next head is
\[
(E+1)\bmod10+(14+1)\bmod10=E-4\ge10,
\]
contradicting the known phase57+b head8.

The revised finite checker checks the full eight-edge relation directly,
with prefix lengths3,3,3,3,2,2,2,2,1. It retains every partialEdgeB condition,
known head, high exit and consumed exterior cell. The actual consumer uses
edge_partial_prefix on each original source row and its exact omitted suffix,
including width3. Each offset receives its own closed check.

No cap witness or P196 verdict follows. Global third2 exclusion additionally
uses the existing Forward49 table to force the full prefix[10,6,2].
That downstream composition belongs to494839.

## Relationship to the checked proof

[The registry](../../../../lean/registry.d/W20ScalarT240OuterThird49.json) maps the final obstruction to [the direct eight-edge finite proof](../../../../lean/P196/W20ScalarT240/OuterThird49Finite.lean) and [its actual-cap consumer](../../../../lean/P196/W20ScalarT240/OuterThird49.lean). The consumer's only extra width premise is `3 ≤ width`; every prefix and omitted-suffix carry comes from the same original cap rows. [The current report](../../../../reports/W20ScalarT240OuterThird49.md) and [original receipt](../../../../reports/research/W20ScalarT240OuterThird49/verification.json) give the accepted scope. The separately published [final intake binding](../../../../docs/audit/final_intake_binding.json) records the same canonical correspondence; the displayed paper derivation remains supplemental.

The displayed `A/B/C/D/E` derivation is a supplemental paper explanation. The registered Lean proof checks the direct shared eight-edge relation; it does not register each displayed intermediate identity as a separate endpoint. The separate [diagnostic counts](diagnostic-result.json) and external implementation correspondence retain their computational status.
