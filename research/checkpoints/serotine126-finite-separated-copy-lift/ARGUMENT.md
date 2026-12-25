# Finite separated-copy lifting

Status: complete two-module, three-endpoint Lean source and expanded imported audits; native and independent review pending. The Deep010a consumer is complete. No proof execution or new orbit enumeration has occurred.

For a spacing M and a canonical n of width L at most M, define C=10^M+1 and copy n as the decimal word n, followed by M-L zeroes, followed by n. Its canonical width is M+L. The existing accepted joinDigits value and reflection identities give value(copy)=Cn and reverse10(Cn)=C reverse10(n), including when n ends in zeroes. Therefore step(Cn)=C step(n).

For any supplied finite canonical history with widths W_t at most M through horizon T, induction gives orbit(Cn,t)=C orbit(n,t) for every t at most T. The construction gives canonical digits at width M+W_t. At each original outer index i<W_t, the copied pair coefficient equals the original coefficient; each inserted middle coefficient is zero, and each high-copy coefficient repeats an original coefficient. Consequently every original outer prefix and each all-low row are preserved.

The global carry is not chosen independently. The accepted Agent105WidthSupport9df76b.canonical_step_width identity states W_(t+1)=W_t+carry_t. Applying it to both supplied canonical histories and cancelling the common spacing M proves equal actual carry bits at every t<T. Finally, reverse10(Cn)=C reverse10(n) and C>0 give palindrome equivalence by Nat multiplication cancellation. Thus any first-palindrome time within the horizon is preserved.

Completed source application: consume the already accepted Deep010a endpoint at seed10000749946. Its eleven canonical widths are11,11,12,12,13,13,13,14,14,14,14, so every M>=14 gives initial widthM+11 and the same ten-step first palindrome, actual clock0101001000 and first-seven prefixes. No accepted seed trajectory is re-evaluated. The two-copy multiplier changes the mod99 phase; it must not be described as preserving the original exact phase4 shadow. The complete phase5 corollary uses the accepted Temporal doubling theorem separately from finite separation. Since the original seed is divisible by11 and has residue22 modulo99, either possible multiplier residue2 or11 gives the same doubled seed residue44. The Temporal formula then identifies every copied-orbit residue with original Deep010a at time t+1 and hence with orbit196 at time t+5. This argument remains valid after packet overlap; integer orbit equality does not.

The resulting family would show that lower width bounds plus this finite local history cannot alone exclude ordinary controls at arbitrarily large widths. It does not place any control on the actual196 orbit, identify an infinite trajectory, or resolve P196.

Duplication check: current Issue481 comments and indexed replication/padding sources were read; peers140 and134 report no conflicting exact finite-control lifting assignment. Accepted X07GuardBridge.Digits is reused, not reproved. AgentN29AffinePackets is a related paper-only moving-packet format; PaperSignedPadding covers a different legal complementary-phase class. The precise direction is announced in Issue481 comment8063439777.

Native obligation: compile this complete source with its genuine original dependencies, replay the same object, then check the full imported type and axioms. No accepted input should be rebuilt merely to obtain another proof receipt.

## Exact source contract and remaining verification

`FiniteSeparatedCopy.finite_history_copy` has seven explicit arguments and six conjunction fields. `Deep010aSeparatedCopy.deep010a_copied_control` retains all twelve components of the accepted control at the scaled seed, including the literal row values multiplied by the same factor; its full imported type contains no table-membership premise. `deep010a_copy_mod99_shadow` has two Nat arguments and no spacing premise, since only its modular assertion is all-time.

The canonical rows and prefixes come from one history. No low or high carry is supplied independently. The original fourth prefix at row6 is5, so this family does not realize or refute the separate NineZeroSix subcase whose row6 fourth is6.

The source packets are immutable at source origins8d5ebd92a9eb01d35b52dab015a3e990a585f3df and20b947b3d276199c713dbc4a96500262dae27e31. Full audits are named FiniteSeparatedCopy.ImportedAudit.lean.txt and Deep010aSeparatedCopy.ImportedAudit.lean.txt. The genuine Deep010a original native receipt is retained in PROVIDER_BINDINGS; its archive custody remains pending. Existing X07/Agent105 source identities are pinned, with their unknown original object/receipt fields left null. Twenty actual author byte/type/API-usage checks passed; no native acceptance is claimed.
