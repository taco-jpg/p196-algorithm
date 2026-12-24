# Fast proof repair01 — static correspondence

**Status: source-only candidate; uncompiled 和 unapplied.** Date: 2026-12-24.

Only the proof body of `sccCheckFast_eq_sccCheck` changes. The candidate replaces `unfold sccCheckFast sccCheck; dsimp only; exact conclusion_first _ _` with the exact nine local `r/s/b/y/d/z/u/C/G` lets copied from `sccCheckFast`, followed by `exact conclusion_first C G`.

The imports, options, namespaces, definitions, both theorem signatures, Boolean identity proof, comments, 和 axiom-print commands are byte-identical. All seven transition expressions 和 both C/G expressions are preserved. The resulting theorem type is definitionally the same arbitrary-Nat equality, with no added premise or admission.

The candidate avoids an explicit generic simplifier traversal. It still requires Lean to check definitional equality, so this static review supplies no runtime, elaboration, or replay guarantee. The parent owns application after the actual active gate verdict.

The active source remains SHA256 `6dce9a1ba46cd4250a7e9393cab760ac93cb7ced3313e6d7f935f267bf52ca77`. Candidate SHA256: `fa87a03e531b8246cdb6ca782d8a48e0dba9fcf1beb181b10518eefaa2fc213e`. Diff SHA256: `495402ba7f95ba437e6ef4c2db76475117b970a2bd7b1321ded48a68f3778c7b`. The companion JSON records exact paths 和 checks. No compiler, replay, graph query, or numerical search was launched.
