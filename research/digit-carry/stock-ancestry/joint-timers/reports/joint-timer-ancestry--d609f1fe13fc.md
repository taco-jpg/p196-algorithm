# Joint layered inverse synthesis and movable-cut pumping (2026-12-31 Pacific)

Status: **NO decimal existence certificate.** Exact arithmetic and paper argument, with one SOURCE_ONLY / NOT_COMPILED Lean draft. The original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence definitions are untouched. The JS center is a literal digit; the original Lean Word center is doubled. This extends the [prior 11-clock synthesis](../affine-inverse-contact-20261231/README.md), not a random bounded seed scan.

## 1. Twelve-clock joint ancestor with all four independent stocks

The previous chosen 11-clock ancestor was rootless. Instead of attempting to extend that *fixed* word, solve the entire 12-layer original carry system jointly, with target P53 timer (U,H,V,Z)=(15,13,15,7) and arbitrary independent loop extensions. The calendar is GFFF GFFF GFFF. Lock the genuine periodic exterior through cut60 to phases 12..24 of the prior actual thick timer. At cuts60,125,190,252 require self-loops in all layers, with coefficient9 in layer4. Prefer candidate product states whose 11-layer suffix is close to the previous successful witness; this is an ordering heuristic only, not an additional mathematical constraint. The first unguided search reached its 1,200,001-visit budget, deepest cut190, with no exclusion. The guided search succeeds at 1,609,798 visits.

The actual oldest row has 254 pairs, true center4 (Lean coefficient8), and all four pump symbols9. Its target has 256 pairs and no center. U and V remain9 in every phase; H and Z are initially9 and both change at phase5 to 18 and 0 respectively. All four independent parameters are arbitrary nonnegative integers. Each fixed base row has an odd paired coefficient; independent direct whole-integer checks passed all 78 tested rows. Exact repeatable cut ports and literal true terminal equations imply the full parametric family by induction, not extrapolation from the controls.

Witness: twelve_clock_joint_witness.json, commit dad75720cf9c5196dcbc6ba64b031ca207f89eeb. Reproducer synthesize_joint.js, commit 0b457cf44c04bb805ba523e524395a9f9ac740d7.

## 2. New movable-cut pumping method and 14-clock ancestor

The exact subset-periodicity inverse cover of the 12-clock source gives the following complete results over all four independent natural extensions. F accepts both residue cells, FF accepts all six cells; G, GF, FFF, GFF each accept none. Thus every member has two F predecessors (not necessarily with the old homogeneous pump cuts) and no depth-three predecessor in either possible longer calendar. Longer histories are then impossible by taking their last three edges. This is a property of this one synthesized family, not of all P53 timer ancestors.

Keeping the exact old insertion cuts and requiring two earlier homogeneous9 self-loops fails on the base word (2815 DFS visits, exact finite search; not an all-width exclusion). The better method is to move the cuts **within the same independently padded stock**, rather than fix the cut chosen by a previous synthesis.

General lemma: take an exact layered inverse path for a fixed finite calendar with finite product state set S, including all lower/high carry bits and pending digits. In an interval of at least |S| target columns all of the same symbol, its |S|+1 cut states contain two equal states. The intervening synchronized column block is a closed Walk. Pump that block in every layer. Since entry and exit ports coincide, the original exterior and true terminal equations remain valid; the target adds exactly a multiple of the constant stock symbol. For disjoint such intervals, the pumps are independent. For safety, retain an odd pair witness in every base row (or an actual unequal emitted digit pair outside the variable part). Inserting copies never deletes that witness. For earlier F,F, the product has just 16 states; 16 extra cells per stock suffice. This is an exact existence proof for the pumped finite history whenever the padded target admits a safe product-state path. It does not rely on the cycle being a self-loop or on identical old cut positions.

Apply this to the 12-clock source with 16 extra copies at each of its four stock cuts. Search the two earlier F layers jointly, with bitmask tracking an odd pair in each earlier row. Success at 377 visits. The selected repeat blocks happen to have length1 at padded cuts [60,143,222,300]; the earliest rows again have all four homogeneous9 pumps. The resulting 14-clock calendar is FF GFFF GFFF GFFF. The oldest literal center8 (Lean coefficient16), 318 pairs. All 56 physical pump-port equality checks and 90 independent integer row controls pass. The 14-clock source has no predecessor for either single-step calendar, as also follows from the exact depth-three exclusion above.

Sources:
- twelve_clock_source_inverse.json c257e169c7ea01b5defb1085c8f783f80cf1e1c3
- extend_flat.js 301d3510beb997e485660596d3caf6441d404f9e (fixed-cut failure)
- extend_periodic.js c1a2da15b17c8eddd3060f9a7540b65a87619f31
- fourteen_clock_periodic_witness.json b450a31067f2186f60a5d64d60d0c425201eaa50
- fourteen_clock_source_inverse.json 267fd34fcd279bcf5721d5e692a05e15f3a4be6b

## 3. Alternative joint 15-clock source, not an extension of the rootless 14-clock source

The depth-three exclusion rules out attaching three more edges to the *same* twelve-clock source. Re-synthesize the entire 15-layer history, now calendar FFF GFFF GFFF GFFF, with the actual periodic head at phases9..24, stock symbol9 required at layer3, and guide transitions by the previous 12-layer witness. The new 12-layer suffix is allowed to differ internally. Success at 577399 visits. The oldest word has 254 pairs, true center4, four independent nine-stock loops at [60,125,190,252]. U,V remain9; Z switches9->0 at phase7, H switches9->18 at phase8. Thus the independent staggered physical births persist behind a longer actual history. 96 independent direct integer rows pass. All original cut equations are checked by the same generator used by the prior original certificate. Padded cuts [60,126,192,255], 455 exact arithmetic checks. The draft FifteenClockFourNineAncestor.lean reuses MultiwallCutMacro.Valid, step_of_valid, CompleteStep and original SafePath; no intentionally introduced axiom or forbidden tactic. It is SOURCE_ONLY / NOT COMPILED, no kernel result is claimed.

All-width inverse cover: both F and G reject this particular 15-clock source (one residue cell each, zero accepted). In particular the synthesized source is rootless despite the periodic exterior. A distinct joint 16-clock search (GFFF repeated four times) with the prior 15-layer history used only as guidance reached its 1,800,001-visit budget, deepest cut99. The state IDs remain exact Number integers, but the composite DFS index*product key could exceed MAX_SAFE_INTEGER; the replay uses a string pair key to prevent aliasing. A budget failure does not exclude any possible 16-clock family.

Sources:
- fifteen_clock_joint_witness.json 8a171d99609f5dff6f6447f7c1818321b775b4a7
- fifteen_clock_source_inverse.json a03a9221e5c299ff52415d44d892203e525181ea
- FifteenClockFourNineAncestor.lean 1b6483a3a5a3f92933d1263e62cada747e1b85f7
- continue_joint.js 08462f19d7d2b192a3a579ecb835c308325caf0d
- source_inverse.js a35a75293b11de51d43754f63a1667acfd3f37f7

## 4. Reproduction and decisive remaining obligation

Run the Node scripts from this directory. source_inverse.js takes 12,14,15; extend_periodic.js reproduces the 14-clock family; continue_joint.js takes 15 or16. To generate the Lean draft from the 15-clock JSON, use the previous generate_lean_ancestor.js function leanDraft, rename namespace to FifteenClockFourNineAncestor, replace the introductory Eight actual steps text with Fifteen actual steps. The exact family and true physical centers are preserved in the JSON files.

The existence problem is not solved by any of these finite paths. The new construction shows why fixed-coordinate inverse searches can miss feasible arbitrary-stock ancestry; movable synchronized repeat blocks yield independent unbounded stock families from a sufficiently padded exact inverse witness. To get actual existence, target a regenerative inverse relation whose old source cap language maps back into a previously accepted target language and reduces true width, with uniformly bounded finite roots, or obtain a forward-closed safe family. Do not simply extend the fixed 15-clock witness: it is rootless. Nor treat unbounded widths at fixed time as unbounded safe depth from bounded roots. The next substantive gate is to impose repeated inverse-language closure across the internal caps jointly, not simply keep increasing a finite calendar. No fixed family here passes that gate.

Public reference check still reports decimal existence as open (https://en.wikipedia.org/wiki/Lychrel_number). Repository research was reviewed directly via current commits and the prior checkpoints. Serotine registration attempted, rejected with AGENT_LIMIT; no agent displaced and no message posted. Local lean/lake unavailable. Concurrent GitHub writes caused two transient create-file conflicts; retried successfully without changing other files. No kernel verification performed.
