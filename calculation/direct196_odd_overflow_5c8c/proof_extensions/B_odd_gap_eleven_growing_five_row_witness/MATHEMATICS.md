# Two complete growing predecessors for the retained odd-gap family

Status: SOURCE_ONLY_UNCOMPILED. This packet proves statements about the original complete coefficient-word operation `Agent8.stepWord`. It has not been compiled or added to an active controller.

Set `K = 2*r+2` and `m = 2*r+7`, with arbitrary natural `r`. The complete odd word with half `a` and centre `z` is the existing `oddMirror a z`; the complete even word is the existing `mirror a`.

| Row | Half | Centre | Complete width |
|---|---|---|---|
| D | `[11,11] ++ 0^m ++ [11,11,11]` | 0 | `4*r+25` |
| E | `[5,15] ++ 9^m ++ [15,5,5]` | 10 | `4*r+25` |
| F | `[2,17,14] ++ 9^(2*r+5) ++ [4,7,12,12]` | 4 | `4*r+25` |
| G | `[1,8,17,9,4,4] ++ 9^K ++ [12,3,6,6]` | 2 | `4*r+25` |
| U | `[10,7,9,9,14,9] ++ 9^K ++ [2,10,5,10]` | even mirror | `4*r+24` |
| V | `[9,17,1,8,6,3] ++ (6,3)^r ++ [6,12,9,0,5]` | 14 | `4*r+23` |

The public chain retains the SAME complete words and all five original maps `V -> U -> G -> F -> E -> D`, with scan carries `1,1,0,0,0` respectively. It has no supplied predecessor equality or unproved existential selector. The two new growing maps are proved by full decimal scanning, including each reflected half and the final carry. The three nongrowing maps are reused from the existing complete OddPath fibers. No table, closure proof, graph search, or parameter census is repeated.

## Complete even source

For every natural `K`, define

`L_U = [0,8,9,9,4,0] ++ 0^K ++ [3,0,6,0]`

`R_U = [1,0,8,0,0,4,9] ++ 9^K ++ [3,0,6]`.

Both have length `K+10`. The complete original normalizer returns

`normalize U 0 = L_U ++ [1] ++ reverse R_U`.

Its final scan carry is 1. The existing `pair_odd_halves` theorem turns this exact normalized word into `oddMirror (zipAdd L_U R_U) 2`. The only variable alignment is

`zipAdd (0^K ++ [3,0,6,0]) (9 :: (9^K ++ [3,0,6])) = 9^K ++ [12,3,6,6]`.

The proof is induction on `K`; each successor removes one `0+9=9` pair. This proves the complete U-to-G map for every `K`, not only even `K`.

## Complete odd source

Write `A_r = (6,3)^r`. Define

`L_V = [9,7,2,8,6,3] ++ A_r ++ [6,2,0,1,5,4]`

`R_V = [1,0,7,1,8,6,3] ++ A_r ++ [7,2,9,0,6]`.

Both have length `2*r+12`. The complete original normalizer returns

`normalize V 0 = L_V ++ reverse R_V`,

again with final scan carry 1. The original `pair_halves` theorem yields the even mirror of `zipAdd L_V R_V`. The variable alignment is

`zipAdd (A_r ++ [6,2,0,1,5,4]) (3 :: (A_r ++ [7,2,9,0,6])) = 9^(2*r+2) ++ [2,10,5,10]`.

Each successor removes `6+3=9` and `3+6=9`. Thus the image is exactly the SAME U word with `K=2*r+2`. The theorem also retains V's symmetric shape, positive outer coefficient, every coefficient below19, and the true singleton centre14 at index `2*r+11`.

## Reused nongrowing join

The existing `centre_four_has_third_nine_prefix 0 (2*r+2)` gives the SAME G and F words. Its first parameter counts the number of pre-switch nine loops minus one; hence choosing zero retains one such loop and gives `G(3)=9`, not the excluded early-switch value4. The existing `first_inverse_fiber (2*r+7)` gives E-to-D. The public chain extracts the original full step equalities and zero carries from those complete fibers without changing their supplied word.

## Attribution and exact limits

The `r=0` V coefficient word agrees with the already recorded m7 ordinary control from seed `99186369905700030000080`. This packet assigns no new-example credit to that sample. The retained `BOddGapElevenSixteenPumpBase` source is a fixed `Fin 1` example with parameter51; its row-index binder is not an arbitrary family parameter. A separate saved scope review finds its m51 G coefficient at index4 is9, while this family has4. The two tuples therefore represent different branches.

The m25/m35 immutable source locator is retained, but those complete source bodies were not present in the bounded shared cache used here. No unperformed comparison with them is claimed.

The public results concern complete coefficient words. They do not assert an actual196 occurrence, first palindrome, a sixth predecessor, or an ordinary integer chosen uniformly in `r`. The positive symmetric bounded sources and their exact centres are retained for a later application of an existing canonical-realization interface. No new realization theorem is introduced here.
