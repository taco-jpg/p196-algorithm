# Actual V3 protected-front obstruction

**LEAN-VERIFIED at source `180769d9d2749fa77b8ae7711dadb7da11f83234`. P196 remains unresolved.**

[Run 51534837092](https://github.com/taco-jpg/p196-algorithm/actions/runs/51534837092), job159269536807, passed60 module builds,50 fresh official lean4checker replays,10 unchanged source-bound accepted modules, 和327 endpoint axiom audits. This is the changed-file gate against `f0226331937874c910faa84d6bf48c4f426e94a3`, not a full-main build. The owned50 modules contain259 endpoints; the10 unchanged P8ReturnReachability modules contribute68 reused endpoints.

The [receipt](../reports/verification/V3ProtectedFront_180769d.json) 和 [complete original artifact](../reports/verification/V3ProtectedFront_180769d_full.zip) preserve the source, dependency 和 replay bindings. Lean4.19.0, the canonical verifier 和 resource/axiom rules are unchanged. The earlier29-module receipt remains a separate historical checkpoint.

## Same ordinary source throughout

Let a≥1 be the exterior U20 tile count, q,k≥0 the neutral parameter 和 inner V3 tile count, 和 c select P0=U0++[16,4,7] or P0=U0++[7]. Set N0=SourceCapture.originalValue q a k c 和 N(t)=orbit10 N0 t. The designated neutral block has length q+3.

N0 is the value of the raw phase4 word. Its actual digit pairword S(N0)=pairs(digits10 N0) has phase5. Its first periodic mismatch is at absolute index58+20a, with potential23. The protected four-cell window starts two cells earlier 和 fits inside the actual first half.

## Exact contact 和 subsequent cap change

The recovered943-state source restriction retains both inward carry values. Its potential is0..51 和 satisfies

    phi(next)-phi(current)=22*(position(next)-position(current))+5.

The physical adapters derive the real carry, complete preceding prefix, clock 和 half-word fit from the actual ordinary source. All32 boundary-crossing edges reach one state: phase4, residue0, value1, neighbor9, potential0, absolute index39. Therefore

    -23=22*(39-(58+20a))+5T,
    T=88a+79.

ExactContact provides actual protected observations at every t<T 和 the complete target pairword

    S(N(T))=frame(B4++[1,9],E).

The literal cap remains present at contact. Contact itself does not assert clock failure, palindrome formation or orbit termination.

AfterContact continues that full frame through eight actual normalizations, using the existing branch_factorization 和 both inward carries. Its prefix-domain sizes are1,2,4,4,8,9,18,19,38. At timeT+8=88a+87, the actual pairword agrees with B4 through index37, has an in-bounds index38 equal0or9, 和 therefore no longer begins with B4, whose index38 is1. No future clock is assumed.

Some relaxed port histories first change the cap after six or seven steps. The theorem does not identify eight as the universal earliest change. All eight sampled original-source controls first change it after eight; that stronger sampled observation is computational only.

Every retained prefix contains an odd coefficient. FiniteSafety reuses the existing pairword parity theorem 和 proves that the same N(t) is nonpalindromic for every t≤88a+87, including the cap-change integer. This remains finite safety.

## Necessary return clock

For t<T, equality of N(t) with either original family of positive exterior widthb, allowing changed neutral 和 inner reserves, implies

    t+88b=88a.

ReturnTiming derives phase equality from the published cap-prefix injectivity theorem. Actual View uniqueness fixes the mismatch position; the returned phase5/residue19 has potential23. Every positive-time return in the protected interval consumes exterior stock. For a≥2, time240 is protected 和 cannot be such a return.

This excludes neither arbitrary rec0 caps nor the independent W20ScalarT240 head9 branch, which lies outside the captured component. No actual196 ancestry or all-time P196 verdict is supplied.

## Where the proofs 和 evidence live

All Lean paths below are relative to lean/P196/.

| Obligation | Source / principal endpoint |
|---|---|
| Actual local window 和 complete prefix | V3ProtectedFront/Window.lean; PrefixPreservation.lean |
| Arbitrary positive exterior width | V3ProtectedFront/PrefixLift.lean; SourceCapture.lean |
| Supplied closed finite certificate | V3LateRefill/ProtectedFrontCertificate.lean: step_certified |
| Unique contact state | V3LateRefill/ContactStates.lean: contact_state |
| Actual next View or boundary frame | V3ProtectedFront/Advance.lean: physical_step, physical_contact |
| Ordinary induction 和 exact time | V3ProtectedFront/Horizon.lean; ExactContact.lean |
| Complete subsequent normalization | V3ProtectedFront/AfterContact.lean: original_cap_changed |
| Nonpalindromicity through cap change | V3ProtectedFront/FiniteSafety.lean |
| Exact return timing 和240 exclusion | V3ProtectedFront/ReturnTiming.lean; SourceNoReturn.lean |

Registered endpoints are in lean/registry.d/V3ProtectedFront.json 和 V3LateRefill.json. Canonical P8ReturnReachability sources are reused unchanged; reports/research/V3ProtectedFront/P8PhaseReuseManifest.json pins their published source 和 replay evidence.

calculation/v3_late_refill/REC0_RECOVERY.md supplies source hashes 和 portable reproduction commands. after_contact_prefix.py regenerates the exact finite receipt 和 AfterContactData.lean; both were reproduced byte for byte. Independent semantic reviews are preserved in reports/V3ProtectedFrontContactSemanticReview.md, reports/verification/V3ProtectedFrontSemanticReview.json 和 reports/V3ProtectedFrontAfterContactSemanticReview.md.

The latest actual checkpoint 和 verification status are in research/checkpoints/v3-protected-front-e764/README.md. Semantic review, compilation 和 official replay are separately recorded. This accepted source covers the exact statements above; later draft extensions require their own receipts.
