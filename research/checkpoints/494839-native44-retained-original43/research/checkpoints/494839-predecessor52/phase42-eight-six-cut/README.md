# Original42 prefix exclusion

Status: PENDING CANONICAL VERIFICATION.

The candidate [Terminal42EightSixCut.lean.txt](Terminal42EightSixCut.lean.txt) exposes one original-cap endpoint:

```lean
caps_phase42_eight_six_excluded
  (width : Nat) (rows : List (List Nat))
  (hc : capsB width rows = true)
  (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
  (rows.getD (b + 42) []).take 3 ≠ [4,8,6]
```

No B2 or B14 history is required. Existing width-four necessity supplies the observation width. The original rows at offsets 0, 80, 160 remain distinct.

## Same-row argument

Assume that the actual42 prefix is [4,8,6]. Existing HeadDomains fixes actual41's head to2. Apply the original physical-prefix projection at41 with three observed coefficients and the actual suffix-normalization carry H41(3). The three output equations force actual41.take3=[2,4,3] and that same H41(3)=0. All coefficient bounds and the binary inlet bound are projected from the accepted partial edge.

The original40 head is also2. Apply the moving40 physical-prefix projection with four source coefficients, three target coefficients, and actual H40(4). Since the target is the same actual41 prefix, the output equations force actual40.take4=[2,0,13,9] and actual H40(4)=0. The actual left inlet at40 is0; normalizing that source prefix gives actual L40(4)=1.

The accepted moving-nine-tail theorem now applies at depth4 to the full original40 edge. Its source coefficient at index3 is9, source low/high carries are1/0, and the same actual41 target has high carry0 at depth3. Its contradiction proves the endpoint. No new suffix induction, scalar-zero assumption, or row-period identification appears.

## Arithmetic and reuse

The two inverse lemmas use symbolic coefficient and binary-carry bounds. They do not enumerate a prefix domain. The only closed decisions instantiate original ports and bulk heads at the three offsets. The physical-prefix projection is reused from PrefixWindowCaps; the final obstruction is reused from the accepted MovingNineTail module. List and caps projections are credited local copies of the established adapters.

This is distinct from a claim that an allowed prefix extends to a complete cap. It removes one actual prefix under the original cap definition. It does not decide the global P196 problem.

## Exact source history

[PRIOR_SOURCE.lean.txt](PRIOR_SOURCE.lean.txt) preserves the initial 9fa8 candidate. The final source changes only the low-carry proof's two tactic lines to `rw [exact40,ports.2.2] <;> rfl`. Reversing that hunk recovers the prior source exactly. All statements, imports, options, arithmetic, and remaining proof bodies are unchanged.

[REGISTRY.preview.json](REGISTRY.preview.json) selects one module and one endpoint. [MANIFEST.json](MANIFEST.json) binds source bytes, dependency sources, report, and this argument. Compilation, official replay, and axiom audit remain pending; no compiler, census, solver, or ref update occurred in preparing this packet.
