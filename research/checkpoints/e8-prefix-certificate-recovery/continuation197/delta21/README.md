# Root197 CP21 — complete homogeneous-shadow obstruction

**P196 remains OPEN. This checkpoint is SOURCE_ONLY_UNCOMPILED.** The selected Lean source has independent exact-source review77+20 with zero corrections. No new native acceptance is claimed.

## Exact statement

`P196.NeutralNineCap.AlternatingOneStockShadow` supplies `alternating_original_one_stock_no_full_shadow`. Its inputs are one exact `Charge.step` cap orbit `(B_t,c_t)`, initial bulk6/12, initial stock at least2, original initial mirror admissibility, 和 adjacent computed cap clocks summing to1.

Write `g_t = capClock c_t B_t`, `W_0 = 2|B_0| + m_0`, 和 `W_t = W_0 + growthPrefix g t`. The excluded `FullOneStockShadow` requires, at every time, that the SAME original `iterPairs` history has width `W_t`, that `2|B_t| <= W_t`, 和 that every physical coordinate equals `mirrorRow B_t c_t (W_t - 2|B_t|)`. Remaining stock0/1 is explicitly permitted.

## Critical joins

Consecutive certified widths derive equality of actual carries with computed cap clocks even after exhaustion. A general cap-length bound comes from original normalizer length 和 trim decomposition, with no stock premise.

At the first positive reserve failure T, a preceding flat edge has source stock2 or3. The stock2 branch gives an odd center8/10, incompatible with a cap-fitted6/12 shadow. The stock3 branch gives middle pair7/11; this forces stock0, which is permitted. Its last cap entry supplies the existing guard, after which cap length gains at least1 over a pair while width gains only1, contradicting cap fit.

A preceding growing edge leaves stock1. The existing terminal guard 和 guarded pair force stock0. The intervening growing source must have stock1 by the stock-independent cap-length bound. Its target last-cap index is the original center cut, so the existing suffix theorem applies at `j=k`, including an empty suffix. A second guarded pair violates cap fit. The argument consumes original states through T+4.

This refutes the specified certificate family. Actual196 entry, arbitrary evolving-center continuation, unrestricted original alternation, 和 P196 remain unresolved.

## Source 和 review

- Selected source: `fd2e152f2691a92f80f236ce93ebac224337e1e1`,20015B,SHA256 `abdce0aaf5ddf0b64106eebe1605831a84b63adeadcdd6e45a4600448402e527`.
- Complete author: `b86351bda2aa72ee1bc9df5bcee479e4bbc736dd`,212016B.
- Independent peer: `dc89921e30d26fa997548bc73b70e3a2e08b31f9`,116824B,77 checks+20 findings, zero correction.
- `evidence/StatusQualification21.json` updates historical metadata while preserving all frozen bytes. The actual module is `AlternatingOneStockShadow`; the earlier CP20 label was prospective.

CP20 `0a185a33e5849fee5d0acd65ba4443131122dadc` preserves the complete finite-prefix, first-flat, center-exhaustion 和 native-control records. Earlier dependencies remain in the parent chain. This additive checkpoint contains no active source/ref mutation.

## Native custody 和 continuing coordination

The original finite-joint session28510 和 finite-width session53933 remain `UNKNOWN_DO_NOT_REINVOKE`; only their original receipts may resolve them. Root's execution service last failed HTTP502 before process creation.

Current exclusive conditional first entries are cf3→native965/grant21185; canonical importLean-only Core→native964/grant21337; d1→native963/grant21408. Native970 explicitly returned d1 unentered in21351. No acknowledgment or terminal receipt for the current owners was observed through21440; manager follow-up21453 requests a disposition. Missing acknowledgment is not a failed theorem.

The frozen full-shadow author predates that d1 reassignment 和 the closed d30/f0d peers. The qualification file supplies those changes without modifying source or author bytes. The optional compact handoff34cbfa89 remains creation-unconfirmed after an HTTP502; it is not required for recovering the fully published source, author, or peer.

Current research coordination is existing issue506, following issue505's2500-comment capacity handoff. The native964 alias-template ancestry ceiling is respected; a constructive outer-boundary escape is being compared with that owner's current work. Native966 received exact API request21455 for a distinct variable-center/safety coupling. No future6/12 recovery or actual196 entry is assumed.
