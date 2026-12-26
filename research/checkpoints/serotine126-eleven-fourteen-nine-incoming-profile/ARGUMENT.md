# ElevenFourteenNine: selected SAME three-predecessor profile

## Statement 和 scope

The source assumes the SAME canonical decimal digits of `orbit 196 k`, `3 ≤ k`, width `4 ≤ W`, 和 folded prefix `[11,14,9]`. Its one full public conclusion returns width at least5 和 three canonical witnesses at exactly `k-1,k-2,k-3`, all at widthW. Each is admissible; each has its full `nextColumns` equality to the next SAME row, exact width equality, nongrowing clock, selected prefix 和 complete first four lower/reflected cuts.

This is a necessary profile, not an occurrence or an impossibility theorem. The native status of this new module is pending.

## Width 和 original-history attachment

At width4, actual folded symmetry equates the target's second 和 third entries, giving14=9. Thus W≥5. The literal inherited `actual_predecessor` helper then supplies each predecessor from the original196 orbit itself, not from an unrelated admissible row. The first clock is forced nongrowing because a growing image cannot have outer11. For the second 和 third pulls, the inherited growing second-column bounds give at most14 after outer5 和 at most11 after outer2, contradicting17 和18 respectively. Every nongrowing clock preserves W, so the same width-five adapter applies three times. The hypothesis k≥3 supplies positivity at k,k-1,k-2, while the last witness may occur at time0.

## The preserved carry corner

For the first third-column cell, `NgCell x 1 0 9 e h` has both solutions `(x,e,h)=(4,0,0)` 和 `(9,1,0)`. The proof retains both as `x=4+5*e`, `h=0`, with e the actual lower carry, bounded by1.

The next two third-column cells produce
`[5,17,4+5e] ← [2,18,11+3e] ← [1,9,5+2e]`.
Their low/high cuts are:
- first: `[0,0,1,e] / [0,1,0,0]`;
- second: `[0,0,1,1] / [0,1,1,1-e]`;
- third: `[0,0,0,0] / [0,0,0,1-e]`.

Here high[i] means the carry at the reflected cut W-i of that SAME row. The first cell is never replaced by the incorrect single coefficient4 claim.

## Accepted Global selection

The accepted `Actual196OuterOneGlobal.actual196_outer_one_tail` is applied to the actual canonical third predecessor, whose head is1 和 second entry is9. Its positive-second conjunct gives `9 ≤ (5+2e)+2`. Since e≤1, e=1. Thus the returned rows are exactly `[5,17,9]`, `[2,18,14]`, `[1,9,7]` with cuts `0011/0100`, `0011/0110`, `0000/0000`. The final Global bound is satisfied with equality; it does not exclude this surviving profile.

## Reuse 和 verification boundary

Sixteen complete private declarations are copied byte-for-byte from ElevenTen83ca9. Fifteen originate in the now accepted ElevenOneabc384 module. The remaining `ng_four_after_ones` is a source-reviewed, native-pending ElevenTen scalar; its provenance is recorded without attributing native acceptance to it. No old module, accepted proof, original endpoint, object, or validator is executed here.

There are three new scalar implications, two binary affine wrappers, three correlated local profiles, 和 one actual-history wrapper. The retained new-only arithmetic diagnostic checked228 assignments with four satisfying antecedents 和 zero failures. It is supporting computation, not a Lean acceptance claim. The executed author checker has54 passing source/API/inverse checks. Root's independent source review 和 any future native run are separate.
