# Actual V3 protected-front obstruction

**LEAN-VERIFIED at source `a104fe9ebe5e3962c75490cfafc6a6e0d8844cb5`. P196 remains unresolved.**

[Run51537812490](https://github.com/taco-jpg/p196-algorithm/actions/runs/51537812490), job159282054527, passed62 module builds,1 fresh official lean4checker replay,61 unchanged source-bound accepted modules, 和331 endpoint audits. The owned52 modules contain263 endpoints; unchanged P8ReturnReachability10 modules contribute68 reused endpoints. This changed-file gate is against `f0226331937874c910faa84d6bf48c4f426e94a3`, not a whole-repository/main build.

The [readable receipt](../reports/verification/V3ProtectedFront_a104fe9.json) 和 [unchanged original artifact](../reports/verification/V3ProtectedFront_a104fe9_full.zip) preserve exact source, dependency 和 accepted replay bindings. The preceding source180769d gate supplied50 fresh replays plus10 unchanged accepted modules for the60-module physical package; its full artifact remains preserved. UniformPump subsequently passed atd9e2e1, 和 ReturnChain passed ata104fe9. The canonical verifier, Lean4.19.0 和 resource/axiom rules remain unchanged.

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

## Uniform pumps 和 variable-duration renewal chains

Write a_i+1 for the actual exterior reserve. UniformPump.original_large_return_decrement shows that an actual return of fixed durationT from any indexa≥T forces

    T % 88 = 0,   b + T/88 = a.

UniformPump.no_uniform_nondecreasing_original_pump therefore excludes a fixed positive-time return with nondecreasing exterior uniformly over ANY taila≥cutoff. Source 和 target neutral/inner stocks 和 suffix choices may all vary witha. The proof choosesa=cutoff+T; it does not reprove the physical capture.

ReturnChain.finite_original_return_chain permits changing durationsT_i 和 source parameters. Each edge retains its own conditions0<T_i<88*(a_i+1)+79 和 its actual ordinary equality. For n edges:

    elapsed(n) + 88*a_n = 88*a_0,   n <= a_0.

The proof retains the stronger intermediate count boundn+a_n≤a_0. ReturnChain.no_infinite_original_return_chain excludes an infinite sequence satisfying those premises. Segments at or after their source's contact are outside this obstruction.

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
| Uniform pump 和 variable-duration chain obstructions | V3ProtectedFront/UniformPump.lean; ReturnChain.lean |

Registered endpoints are in lean/registry.d/V3ProtectedFront.json 和 V3LateRefill.json. Canonical P8ReturnReachability sources are reused unchanged; reports/research/V3ProtectedFront/P8PhaseReuseManifest.json pins their published source 和 replay evidence.

calculation/v3_late_refill/REC0_RECOVERY.md supplies source hashes 和 portable reproduction commands. after_contact_prefix.py regenerates the exact finite receipt 和 AfterContactData.lean; both were reproduced byte for byte. Independent semantic reviews are preserved in reports/V3ProtectedFrontContactSemanticReview.md, reports/verification/V3ProtectedFrontSemanticReview.json 和 reports/V3ProtectedFrontAfterContactSemanticReview.md.

The latest actual checkpoint 和 verification status are in research/checkpoints/v3-protected-front-e764/README.md. Semantic review, compilation 和 official replay are separately recorded. This accepted source covers the exact statements above; later draft extensions require their own receipts.
