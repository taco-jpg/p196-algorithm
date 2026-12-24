# Original fifteen-horizon consumer: source and statement review

Status: static review only; no Lean compilation, official replay, or imported audit. P196 remains unresolved.

Reviewed source: `OriginalFourthPeriodTwelve.lean`, 9402 bytes, SHA256 `603829abb8f65fafd27e17dd69d2bd838c00c1b7e9b38cb1c08c6cc5d3b659da`.

The original finite predicate is unchanged `CoherentFourthUpTo`. Its exact projected equivalence is consumed from StationaryFourthStream, and StationaryFourthFinite supplies the existing Segment/PortOK/Edge/OddGuard interfaces. The new source creates no second checker or projected transition formula.

The source-replacement application fixes the absolute odd cut to1. Generic TwoEdgeBlock uses phase residues for the middle and terminal states, while root4's blocks uses absolute next times. At phase1 both descriptions reduce definitionally to1,2,3, so the direct tuple conversion is valid. The root4 theorem returns the ENTIRE replacement source port and the ENTIRE original middle and terminal ports. The caller neither discards an inlet nor assumes only equality of visible quotients.

The input Segment at origin0 supplies rows0..15, edges0..14, and all original guards ending by15. The generic theorem receives only the odd-start suffix1..15, whose seven two-edge blocks include the comparison block13..15. The replacement produces a closed twelve-edge segment. The pending generic theorem is used directly rather than reproved.

For arbitrary input times, `observation_succ` explicitly transports the target observations at phase11→0. `edge_at_phase` also retains absolute parity using2|12. `guard_at_phase` transports only parity, since all three port values remain explicit. This resolves the principal possible phase mismatch between the original relation and the generic modulo-clock relation.

The generic output starts at original phase1. Defining p(t)=g(t+11) restores phase t modulo12 and parity t modulo2 by a FORWARD translation of an already infinite abstract stream. It does not invent a predecessor of a finite physical state. Complete pair periodicity is retained under translation. The all-time guard proof takes its original odd-time premise before using the generic guard, then applies the original conditional OddGuard. Even-time guards remain vacuous as in the original definition.

`infinite_coherent_up_to` restricts the same complete pair function through the existing exact projection equivalence. The reverse implication in `coherent15_iff_period_twelve` uses this restriction at15. `check15_iff_all_horizons` composes the existing exact finite checker equivalence with the new extension and the trivial restriction of an all-horizon hypothesis to15. No additional finite enumeration or decision procedure is asserted.

The physical endpoint retains Fields.Laws E M16, K+5<M, every original origin+3 margin through15, both uniform physical columns through15, and all five observation equalities through the terminal row15. The independent Observations12 trace is periodic; no all-time periodicity of the physical fields is assumed. The finite-prefix transport keeps the same original v,k and every target-row observation before invoking the abstract extension.

No mathematical/specification gap was identified in this exact source. Fifteen is a sufficient horizon furnished by this construction, not a claimed optimal horizon. The theorem concerns fourth-stream abstract compatibility, not physical realization, a coherent fifth/sixth stream, actual196 membership, or the P196 conjecture.

All dependencies newly written by4/62 remain pending their actual gates. Root4's six-module014 verification must finish before its genuine accepted objects are consumed by the separately declared later hosted gate. Root58's first five-target gate does not include this adapter or either pending OddBlocks/OddSource module. The earlier229-horizon source remains unchanged and remotely preserved.
