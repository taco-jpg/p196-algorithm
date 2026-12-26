# Actual phase-nine values: source-only successor

The new Lean source adds two necessary restrictions for the SAME complete positive `304*k` return. It preserves every byte of the prior 26,554-byte source, including both original endpoint proofs. The whole source remains **UNCOMPILED**; the PhaseEleven provider is also pending.

| Actual hypothesis | New necessary conclusion |
| --- | --- |
| Width at least4; phase11 last four cap cells `[a,6,2,5]` | `a <= 7` |
| Width at least5; phase9 last four cap cells `[6,10,10,6]` | Fifth-last `y <= 15`, `y != 12`, `y != 13` |
| Same phase9 hypothesis, with `y = 14` | Actual entering forward carry is1 |

The second conclusion excludes12,13,16,17,18 using the existing coefficient bound18. Combined with the prior phase11 exclusion of5, the first conclusion leaves only `{0,1,2,3,4,6,7}` as necessary candidates for `a`. No candidate is asserted to occur.

## Phase-eleven bound

The scalar argument uses actual carry equations from the same four columns. Put `q=L(11,1)` 和 `u=L(13,2)`. The odd11, even12, odd13 和 even14 equations give the phase15 last coefficient
`d=6+2*q+u`, so `6 <= d <= 9`.

The retained late terminal fiber supplies `L(15,4)=0`. Applying the actual forward-carry recurrence at the last phase15 source cell gives `(d+L(15,3))/10=0`. Thus `d+L(15,3)<10`: the cropped last-cell equation has no wrapped-digit alternative. Its phase16 penultimate output equals `2*d+L(15,3)`. The existing fiber `{4,9,13}` therefore forces `d=6`, `L(15,3)=1`, 和 `q=u=0`.

If `a>=8`, `q=0` implies `a<=9`. The first phase12 coefficient is then in16..18, its outgoing forward carry is1, 和 the phase13 next coefficient is at least10. That contradicts `u=0`. These are the explicit inequalities in `phase_eleven_six_head_bound_scalar`; no finite census was run.

## Phase-nine predecessor

For the actual phase9 suffix `[6,10,10,6]`, the reverse carry entering the fifth-last equation is `H(9,0)=0`; the first displayed suffix cell instead uses `H(9,1)=1`. The source preserves these distinct coordinates.

With `s9` the genuine forward carry into the fifth-last cell, the predecessor is
`p=(y+s9)%10+y%10`.
The excluded values12,13,16,17,18, or the branch `y=14, s9=0`, force the phase10 suffix `[14,1,1,13]` 和 `p` in4..8 or12..17. Its actual even edge gives phase11 `[a,6,2,5]` with `a>=8`, contradicting the new bound.

The public type retains `hk:0<k`, the original `ReturningRightCaps (304*k) R`, 和 exact width margins. Every row is `word u ++ periodicRow (304*k) R u`. The phase15 source last cell maps to the target penultimate cell after crop1; the raw terminal contributes the target last cell. No extra clock observation, adjacent pair equality, shorter return, or arbitrary interior propagation is assumed.

## Dependency 和 proof status

The sole import remains `EightBulkPhaseElevenTailRestriction`, exact source `a2f1b906cde8aa4009b0c3dacbf08b9da9344109`. Its 102 accepted recursive dependency records remain byte-exact against actual622. That does not supply its pending compiled object or establish a compatible native input for this successor.

Prior source: [a9b8f26e](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/a9b8f26ed3c08415d03cb1df6a440f0ce62128fd).
Prior independent source/API review: [37d705d2](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/37d705d2a84f68004921d352ddef4c333c71cc75).
Current full source: [7ba0eec1](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/7ba0eec1f928abdf76e3d0b0be5139bb5825867c).

The exact insertion inverse, complete API spans, unchanged source history 和 full accepted records accompany this note. Independent review 和 first native verification remain required. Existing frozen cohorts remain unchanged.
