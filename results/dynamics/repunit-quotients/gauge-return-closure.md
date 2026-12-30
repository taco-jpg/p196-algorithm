# X07 gauges and known-family compatibility

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [X07FiveReturnGauge](../../../lean/registry.d/dynamics/repunit-quotients/five-step-gauge/RepunitQuotientFiveStepGauge.json). See the [statement-level coverage evidence](../../../docs/FORMALIZATION_BACKLOG.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

- **PAPER PROOF:** every guarded source with signed word $(1,5,0^{h-4},-5,-1)$ shares the five-step return, for every $h\ge5$.
- The explicit gauge $q=575\cdot10^{h-3}+525$ works for $h\ge6$ and is divisible by eleven at every odd width; at every odd $h\ge7$ it has an actual guarded predecessor also divisible by eleven.
- Every even-width gauge of that five-step family has quotient $5\pmod{11}$.
- **PAPER PROOF:** the direct compatibility graph of T3, published T4A/T4B, the full T5 gauge family, and the published T11 signed-word grammar has no edges after completing the guarded phases. Valid digit gauges do not alter the endpoints.
- A concrete T4A gauge changes the quotient residue from $0$ to $10\pmod{11}$ across its unguarded bridge, so the scalar invariant must not be extended across bridges.
- Scope: no impossibility claim for other bridge families, no all-time decimal orbit, The explicit gauge source is separately LEAN-VERIFIED; the full transition graph retains PAPER PROOF status. Decimal Lychrel existence remains **UNDECIDED**.
- Proof: `reports/dynamics/repunit-quotients/gauge-return-closure.md`. Independent ordinary-integer controls: `python3 calculation/bands/complementary-piston/five-return/gauge_closure_check.py`.
