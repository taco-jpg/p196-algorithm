# Forced low-branch detours C and D

**Conditional four-branch original-decimal criterion, not an existence proof.** This extends [the exact A/B module](README.md) with two natural detours returning to the same canonical outer form `1 K 0`, rather than arbitrary new head templates.

Keep Q=10^m, S=K+R_m K<Q, T=S+R_m S<Q, and require T+R_m T≥Q. Set V=T+R_m T−Q and suppose D=V+R_m V<Q (the ordinary B branch instead requires D≥Q). Require padded S,T,D nonpalindromic. Then the exact first five original clocks are

    1 K 0 → 1 S 1 → 2 T 2 → 5 V 4 → 9 D 9 → 1 L 8,

where L=8Q+D+R_m(D)+1, padded to m+1 places, with 8Q≤L<10Q. Put J=L+R_(m+1)(L).

- **C:** if J≥10Q, set X=J−10Q. Two more genuine growths give `10 X 9 → 1 K' 0`, where K'=X+10R_(m+1)(X)+1, padded to m+3 places. Total duration seven, width gain three.
- **D:** if J<10Q and J≠R_(m+1)J, first `1 L 8 → 9 J 9 → 1 L' 8`, where L'=80Q+J+R_(m+1)J+1, padded to m+2 places. The next inner sum J'=L'+R_(m+2)L' necessarily grows. Then the same two-growth exit gives K'=X+10R_(m+2)X+1, X=J'−100Q, with total duration nine and width gain four.

The forced-exit bound is elementary: L's leading digit is 8 or 9, and under J<10Q its units plus leading digit are at most9. Consequently J's leading and units are both at least8. L' has leading digit8 or9 and units7..9, so L'+R L' overflows. Thus there is at most one extra loop; no arbitrarily long hidden detour is assumed. All original intermediate widths and safeties follow from the literal rows and explicit guards.

`AllMacro` permits A/B/C/D and `existence_of_four_branch_path` gives the original `DecimalLychrelExistence` from an infinite valid sequence starting at one finite K. It covers every original clock despite durations4,5,7,9.

## Verification

- `WholeAdaptiveDetours.lean` exact blob `19cbf1aa51a01160e76840e66b47b7306410cbe8`, imports independently verified WholeAdaptiveK.
- Independent strict Lean 4.19.0 and official lean4checker passed; eight printed endpoints use only propext and Quot.sound. No sorry/admit/native_decide.
- Compile WholeAdaptiveK before this module with the original repository Lean dependency path.

There is an actual finite example using C: the 11-digit seed 14599260000 executes B,A,B,A,B,A,C (34 clocks) to 10353532758447472353540, with all guarded intermediate rows nonpalindromic. Its literal representative reaches additional safe clocks, but no recurring body or alltime seed has been established. This example was checked by ordinary integer arithmetic and is not an additional Lean-certified existence claim.
