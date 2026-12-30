# U18 physical four-ancestor cover and actual196 attachment

Two newly checked Lean4.19 modules establish seven full public contracts. Their exact objects, six successful native receipts, two failed attempts, one interrupted original attempt, complete audits and independent reviews are preserved. P196 remains unresolved.

## Physical cover

Namespace `P196.Direct196Nongrowth.U18FourCover607` uses the original FoldedDecimal.Step and complete words. Define

- U_n=([11,7,18,12,4] ++ replicate(n+7)6, none).
- B1_n=([5,13,18,15,11] ++ replicate(n+7)12, none).
- B2_n=([2,16,18,17,5] ++ replicate(n+7)6, none).
- B3_n=([1,8,9,8] ++ replicate(n+8)12, none).

The three `predecessor1_unique`, `predecessor2_unique`, and `predecessor3_unique` contracts respectively prove that every original Step predecessor of U_n,B1_n,B2_n equals B1_n,B2_n,B3_n. Each has only n,w and its Step premise.

`predecessor4_binary` proves that every original Step predecessor w of B3_n has the full form

```text
∃ a b xs,
  w = ([10,a,b] ++ xs, some6) ∧
  (a=7 ∨ a=16) ∧ (b=2 ∨ b=11) ∧
  xs.length=n+8 ∧ (∀ x∈xs, x=6 ∨ x=15).
```

`four_ancestor_cover` keeps the SAME four words and all four original edges w0→w1→w2→w3→U_n, then derives that complete form for w0. Its nine inputs are n,four words,four edges. No separately supplied growth branch, leading head, center, or finite-prefix assumption is added.

Four fixed pred2 leaf properties use kernel-checked `decide +kernel`; accepted overlap-aware inverse completeness supplies their necessary membership. Heads5,2,1 force nongrowth, while10 forces growth. The accepted full-list inverse identities determine the first three words. The final proof preserves every reflected carry port, the OverflowTail.outer_carry condition, terminal column and odd-center parity; parity forces center6. No converse claiming every displayed binary word is realizable is proved.

## Actual196 attachment

Namespace `P196.Direct196Nongrowth.U18ActualFourCover599` has two public contracts, each with exactly T,n and hU:row T=u18 n.

`actual_u_age_bound` proves 41+4*n≤T. The stronger `actual_u_four_ancestor_profile` proves the conjunction

```text
41+4*n ≤ T
W(T-4) = 23+2*n
row(T-1) = B1_n
row(T-2) = B2_n
row(T-3) = B3_n
∃ a b xs,
  row(T-4) = ([10,a,b] ++ xs,some6) ∧
  (a=7 ∨ a=16) ∧ (b=2 ∨ b=11) ∧
  xs.length=n+8 ∧ (∀ x∈xs, x=6 ∨ x=15).
```

The age argument combines the accepted numeric196 width bound with the exact U_n width. Accepted Foundation decimalLength_of_canonical identifies both canonical widths. The derived age justifies every T−j subtraction. Original OrbitCuts.legal supplies the actual steps; the accepted physical theorem supplies all ancestor conclusions. There is no extra age, width, source head, or assumed cover input.

This closes the physical and actual-orbit attachment gap left by the preceding inverse-language packet. It does not eliminate b=2 or b=11, prove a U_n occurrence, exclude all U_n, or resolve P196.

## Exact verification and failures

Cover source dcfe0190e05ceb5f58c8e6474ebffbc8c9313a5b has object SHA5043bd0483436237af1a19f433fcfda704fd50e606aec786e619e274bb3ac45e. Actual source edd16f5398b18b6c45c9a208cd1bd4b86b2477ae has object SHAf3f29d8b95f6485e23f8df2380e09d6c064c0ac1ec7774f3f789e0bd2009f9f5.

Cover compile/replay/full-audit times:7.283970339/3.209171069/2.304858295s. Actual times:2.041309963/1.262394874/4.975601156s. All six return0 and bind the same unchanged object. Full five3/3/3/3/9 and two3-input audits report only propext,Classical.choice,Quot.sound.

Original fourcover01 launched once, then executor identity changed. Its exact started record, empty log, source/audit and OBSERVATION remain INTERRUPTED_UNKNOWN. Terminal return code and CPU/wall usage are unknown; no fabricated failure, timeout, success or not-run status.

Separately numbered fourcover02 failed with no object. Two private elaboration fixes normalize segment/wordPrefix and supply FourthHeader decidability. Five public headers and four definitions remain unchanged. Actualcover01 failed on an unavailable helper; accepted Foundation decimalLength_of_canonical replaced it. Both actual public headers are unchanged. Exact patches and all failed diagnostics are retained; their diagnostic sorryAx outputs receive no theorem credit.

Final physical source retains historical SOURCE DRAFT/native-not-run comments. RESULT.json and actual terminal receipts establish its later successful status. Six successful calls, two failed calls, one interrupted original launch; publisher/provider native calls0.

## Dependencies and reviews

PROVIDER_BINDINGS.json preserves47 old accepted source/object pairs without copying or rebuilding their bodies. The actual attachment imports the new checked cover object additionally. Original binding metadata names the initial draft; final target identities are separately explicit.

Original semantic review64e34406, repaired/native review90cc5dd2, and actual review1963f2f7 remain distinct, with all authorship disclosures. The original uncompiled conditional adapter19aec636/auditf9fde2e2 remain historical source-only assets in97ef28b1; this new actual module has its own gates.

Completed prefix custody1be2d946 is recovery-only evidence for subsequent work. Its earlier partial58d50d39 remains historical. Growing was recovered from existing embedded capture10e9edd3 under admission388e4363; no provider rerun. Those extra prefix-cut modules are not imported by this actual consumer.

All exact identities, source history, successful/failure logs and recovery commands are preserved. Research Lean files use .lean.in; whole-repository gates/main integration remain separate.
