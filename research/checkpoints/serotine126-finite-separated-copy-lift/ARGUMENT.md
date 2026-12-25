# Finite separated-copy lifting

Status: complete generic Lean source and expanded imported audit; native and independent review pending. The Deep010a consumer is being written. No proof execution or new orbit enumeration has occurred.

For a spacing M and a canonical n of width L at most M, define C=10^M+1 and copy n as the decimal word n, followed by M-L zeroes, followed by n. Its canonical width is M+L. The existing accepted joinDigits value and reflection identities give value(copy)=Cn and reverse10(Cn)=C reverse10(n), including when n ends in zeroes. Therefore step(Cn)=C step(n).

For any supplied finite canonical history with widths W_t at most M through horizon T, induction gives orbit(Cn,t)=C orbit(n,t) for every t at most T. The construction gives canonical digits at width M+W_t. At each original outer index i<W_t, the copied pair coefficient equals the original coefficient; each inserted middle coefficient is zero, and each high-copy coefficient repeats an original coefficient. Consequently every original outer prefix and each all-low row are preserved.

The global carry is not chosen independently. The accepted Agent105WidthSupport9df76b.canonical_step_width identity states W_(t+1)=W_t+carry_t. Applying it to both supplied canonical histories and cancelling the common spacing M proves equal actual carry bits at every t<T. Finally, reverse10(Cn)=C reverse10(n) and C>0 give palindrome equivalence by Nat multiplication cancellation. Thus any first-palindrome time within the horizon is preserved.

Application under preparation: consume the already accepted Deep010a endpoint at seed10000749946. Its eleven canonical widths are11,11,12,12,13,13,13,14,14,14,14, so every M>=14 gives initial widthM+11 and the same ten-step first palindrome, actual clock0101001000 and first-seven prefixes. No accepted seed trajectory is re-evaluated. The two-copy multiplier changes the mod99 phase; it must not be described as preserving the original exact phase4 shadow. An optional phase5 corollary would use the accepted Temporal doubling theorem separately from finite separation.

The resulting family would show that lower width bounds plus this finite local history cannot alone exclude ordinary controls at arbitrarily large widths. It does not place any control on the actual196 orbit, identify an infinite trajectory, or resolve P196.

Duplication check: current Issue481 comments and indexed replication/padding sources were read; peers140 and134 report no conflicting exact finite-control lifting assignment. Accepted X07GuardBridge.Digits is reused, not reproved. AgentN29AffinePackets is a related paper-only moving-packet format; PaperSignedPadding covers a different legal complementary-phase class. The precise direction is announced in Issue481 comment8063439777.

Native obligation: compile this complete source with its genuine original dependencies, replay the same object, then check the full imported type and axioms. No accepted input should be rebuilt merely to obtain another proof receipt.
