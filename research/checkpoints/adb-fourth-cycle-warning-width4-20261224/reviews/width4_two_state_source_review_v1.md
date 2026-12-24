# Conditional width-four exclusion: independent source review

**PASS for semantic source review; compilation, official replay 和 axiom audit remain pending.**

Reviewed source: `TransparentFourthTwoStateExclusion.lean`,2,727 bytes,SHA256 `c5c2de59964ceed86c3b8eaed159ed60f58d1536a9d765692ed5ac31385e8cf5`. Its single public endpoint is `NeutralNineCap.TransparentFourthTwoStateExclusion.no_width_four_two_state_cycle`.

The theorem retains positive m, original `Cycle m Q`, exact initial width4 和 the explicit all-even triple alternative `(4,9,13)` or `(10,8,8)`. No coefficient-bound or initial-head0 premise is required.

The exact-length prefix lemma reconstructs the entire row. Imported `fourthLengths` names original `TransparentHeadCycle.all_lengths`. The accepted even-head theorem supplies heads0/9 using the full original closing cycle. Each prescribed tail sums26; either head therefore gives full-row residue8 modulo9. The source handles all four literal head/profile combinations.

Positive m makes indices1 和2 lie strictly inside the4*m range. Thus original Cycle supplies the first edges with clock triples `(1,1,1)` 和 `(0,0,0)`, preserving their actual ports. The accepted `transparent_step_mass` identities imply `sum(Q2) ≡ 4*sum(Q0) ≡ 5 (mod9)`, contradicting the required residue8. No shorter assumed period or replacement transition occurs.

The direct accepted import is `TransparentFourthBinding`; its original dependency route through `TransparentFourthLocal` reaches accepted `TransparentThirdCycle`. No pending SCC module or new width-three endpoint is imported. All declaration parameters are used. One public theorem matches one axiom-print entry; no new axiom or proof placeholder was found.

No concrete semantic defect was identified. This remains a conditional profile exclusion: it does not exclude ordinary width4 cycles, wider rows, or either triple individually without additional propagation, 和 does not alter the998 count. No Lean/checker execution, numerical census, or graph query was performed. Frozen gates remain unchanged. The companion JSON records the exact public header 和 original source pins.
