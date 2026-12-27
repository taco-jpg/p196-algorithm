# Independent Seventeenth carry-modulo source review

## Finding

The exact a7df426dae7cec5c0927c61b0e06ada2658e9935 correction is acceptable at source-review level, with status PASS_UNCOMPILED. It inserts 126 bytes into the existing private `incoming_nine_bound` proof. No current mathematical or source defect was identified in this bounded correction. The corrected module still requires its own compilation, same-object replay and complete literal audit; the failed original remains failed.

## Observed failure and exact correction

The complete saved original log has 1,124 bytes and SHA256 d38d0dd58d52a416debbe7870b476b41b5e542e8e668f93fd0bb623b984efc8b. Both diagnostics are at original source line 1134:31. The original `omega` split retained an opaque variable for `(8 + carry P (W - 17))/10` in its transformed emission constraint. The current failed source was authenticated byte-for-byte against d83 and the original native receipt. That attempt has one failed compile, no new object, no target acceptance and no replay or imported-audit stage. Compiler recovery through sorryAx is retained only in the failed diagnostic.

The existing proof already has `bit17 : carry P (W - 17) <= 1`, derived by `row_bit` from admissibility on the same P,W. Therefore 8 + carry P (W-17) < 10. `Nat.mod_eq_of_lt` gives the inserted equality `(8 + carry P (W-17)) % 10 = 8 + carry P (W-17)`. The following rewrite normalizes only the existing local `emit17` equality, before the unchanged P17 quotient split. No new hypothesis, witness, width premise or theorem statement is introduced.

## Mathematical consequence after normalization

Write c = carry P (W-17) and b = carry P (W-18). Both are actual carries on the same admissible predecessor and lie in {0,1}. The normalized actual emission under U17 = 9 gives P17 % 10 + c = 1. The existing reflected recurrence gives c = (P17+b)/10, with 0 <= P17 <= 18.

If P17 < 10, c = 1 would require P17 >= 9 and would contradict P17+c = 1. Hence c = 0 and P17 = 1. If P17 >= 10, its upper bound and b <= 1 give c = 1, so P17-10+1 = 1 and P17 = 10. These are exactly the unchanged alternatives used by the next delayed-digit estimate. In either alternative, `(P17+b)%10 <= 2`; the next ordinary digit contributes at most 9, so the retained U18 <= 11 conclusion follows. This is a direct symbolic review; no digit/bit enumeration was executed by this reviewer.

The existing SAME P,W growing transition, P0/P1 bounds, internal W >= 19 derivation and all earlier future B/C/D arguments remain byte-identical. The proof cannot silently substitute a free admissible row: it receives the original `hPU` pointwise actual emission, and every inserted expression names the same P and W already present in that private theorem.

## Complete statement and dependency boundary

All 36 declaration headers and every proof body other than `incoming_nine_bound` are exact. The entire public theorem/proof suffix, all imports/options, and the complete 10,750-byte literal audit are unchanged. The full source and literal types, including their initial LF, agree with the genuine bb5b9bc9fb8805b9721b9e42b3ec82c36f0b7d21 source review. The original 17 binders, 14 proof premises and five conclusion implications remain unchanged; additional_public_premises is exactly the empty list. The genuine prior review remains a historical source-only authority, not a claim that its failed native attempt succeeded.

The current accepted context is independently bound to the saved actual 05889c54e74681e5a4af70b8d2ae9a3ee31bc15e manifest and source graph, with 57 accepted input records and the current target as the 58th graph node: 95 project edges and 5 standard edges. Each accepted object hash matches the original failed-run snapshot, and the genuine 92a91a ThreeFifteenth admission is preserved separately. Those accepted inputs remain restoration-only. This source review neither executes them nor approves any native controller.

## DATA and transport qualifications

All 14 current candidate bodies received fresh complete saved-Git readbacks. The raw current commit, parent, path spine, packet tree and exact 14 additions were checked. The standalone independent checker passes 278 predicates over 20 complete input bodies. It also reproduces all 83 structural author predicates in their exact recorded order. The saved author report contains 85 passing records; its final two predicates perform a small arithmetic enumeration and are authenticated as author results, not reexecuted. No full 85-record independent reproduction is claimed.

The author's initial extracted-type terminal-LF failure, initial report and exact correction remain in the candidate. No current candidate edit was requested. The reviewer previously reviewed the earlier Seventeenth source and related controls, and authored earlier related mathematics; the reviewer did not author this current normalization insertion. Root retains native activation and original intake. No Lean, controller, project-helper, model, original endpoint, ref or canonical-key action occurred during this review.
