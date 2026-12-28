# Early fifth coefficient after [17,3,6,11]

## Exact result and scope

For the SAME capsB width rows witness, an allowed base 0, 80, or160, width at least5 and x at most18, an actual prefix [17,3,6,11,x] forces x in {0,1,5,9,10,14}. The next-base wrapper uses (base+80)%240 on the same rows; no words at distinct bases are identified. Candidate set {13,14,15} selects14, and {9,18} selects9. A caller allowing16 uses the full six-value wrapper.

The new sources are NOT_INVOKED. No graph, physical predicate, guard evaluator or original endpoint was used.

## Symbolic proof and actual cuts

Five exact prefix-step identities keep separate omitted-suffix carries. The prefixes are [11,9,8,z], [3,9,17+s,y], [9,13,7+s,r], [0,7,15+2s+g,v], then [7,13+2s+g,n]. The accepted phase5 second cover {9,10,14} forces s=0,g=1.

For actual phase5 pair [7,14], the heads at phases8 and9 force its depth2 carry1, phase6 depth2 carry1, and phase7 depth2 carry0. The fourth phase8 carry remains independent. ColumnNormalization.highCarryAt_eq connects those depth2 cuts to the respective actual phase5 and phase6 third coefficients and their separate depth3 suffix carries. This forces n at least14.

Three small symbolic preimage proofs then force r=13 or14, z=2,3 or7, and finally the six x values. The statements retain the actual carry equations; no depth3 bit is substituted for an independently chosen depth2 bit.

The actual caps_forward_prefix calls use the exact advances and crops at phases0 and4. Typed beta-reduced getD hypotheses precede rewrites. Full-row length comes from accepted caps_head_data. Every public caps statement keeps the same rows, caps, base and width assumptions. The next-base wrapper invokes the accepted nextBase_allowed theorem.

## Source, API and native projection

Algebra ba9ecf6ddda58420d02d14d3a584a25bddec61c5 and Actual af503abace3e5a15770bfea2957b48055e139605 have21 own declarations,21 complete called contracts,11 whole source texts and16 prints. The deterministic checker passes539 exact source/API/import/history checks. This is static evidence, not Lean compilation.

Algebra alone has1 new,6 accepted,7 total modules and10 prints. The pair has2 new,30 accepted,32 total modules and16 prints. All28 old original rows remain structurally exact. The additional accepted originals are SevenSecond86372 and ColumnNormalizationcfde, with their authentication and installed-raw records retained whole. No held manager420 or Root-reserved new actual source occurs in this cone.

The current API correctly separates equation-style norm at its header/equations. The older SevenSecond API is preserved as a historical snapshot, including its internal-let metadata split. No old source is modified.

## Publication and operation boundary

Algebra creation returned the expected blob identity, but its full remote readback is pending the shared Git403 pause. Actual creation was never dispatched. Exact local bytes and content identities are retained. No unobserved publication is claimed. Runtime owns recovery and the first native invocations. This lane performed no object decode, installation, accepted-source recompilation or native action.
