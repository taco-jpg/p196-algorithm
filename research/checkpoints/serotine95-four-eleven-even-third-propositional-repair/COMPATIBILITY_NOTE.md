# FourEven private tactic compatibility — Lean 4.19.0

The exact failed private proof at source35f51 already splits b,c,u,v,t. The proposed minimal change preserves those splits and the numeric simplification, inserting `simp_all` before the last `omega` through the existing `<;>` combinator. The complete before/after frame and inverse are in PROPOSED_TAIL_CHANGE.json. No source pair is edited by this note.

## Primary implementation evidence

Lean 4.19.0 [LocalContext.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/LocalContext.lean) implements getLocalHyps by filtering declaration kind through isImplementationDetail. That predicate tests kind != default; neither function tests a hypothesis-name underscore prefix. This supports retaining the current names and does not claim that a full elaborator-state trace was observed.

[Omega/Frontend.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/Tactic/Omega/Frontend.lean) obtains getLocalHyps after falseOrByContra. Its addFact and pushNot recognize arithmetic and structured propositions, but their fallback paths do not discharge bare True/False propositions. Its disjunction splitter skips a tested branch when processing produces no new arithmetic facts. The empty-constraint error is therefore not evidence that leading underscores caused hypotheses to disappear.

[Simp.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/Tactic/Simp.lean) invokes simpAll and removes solved goals when it returns none. Adding `simp_all <;> omega` after the existing numeric pass normalizes residual propositional structure and only applies omega to remaining goals. The existing arithmetic hypotheses and all public interfaces are retained.

## Measured versus inferred

Root reports thirteen terminal omega failures at source189:60 for run52054649266/job160953487646, with no usable constraints after the numeric-only pass. R126 did not acquire or reparse that original terminal. The diagnosis that surviving branches contain proposition-only residual structure is an inference from the exact proof and the pinned implementation, not a recorded goal-state trace and not a unique compiler-internal-cause claim. The proposal remains uncompiled until Root's actual future native result.

All four complete primary texts and their original license headers are preserved under primary/. Their Git identifiers, UTF-8 lengths, SHA-256 identities and exact v4.19.0 paths are in PRIMARY_SOURCE_BINDINGS.json. The unrelated default-branch code search was used only to locate LocalContext.lean; every relied-on implementation body was then read at v4.19.0. No default-branch implementation is substituted.

## Authority and contribution

R126 supplied this compatibility analysis and the one-tail proposal. Root owns any actual repair publication; a separate genuine reviewer must disclose this assistance. No scalar census, accepted-proof execution, Lean process, original endpoint, binary payload, intake, native action or ref change occurred in this investigation. The previously sealed current control review remains a source/control review, not Lean acceptance.
