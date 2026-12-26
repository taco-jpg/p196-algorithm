# TwelveSevenNineAffineIncomingProfile

## Result 和 status

The paired Foundation-only source provides two proposed necessary-profile interfaces for target prefix `[12,7+9*b,9+9*c]`, binary `b,c`, 和 `b <= c`. The local endpoint selects `c=b` 和 a nongrowing predecessor. The actual endpoint retains the SAME canonical predecessor at `k-1`, its complete next-column equality, exact width 和 all displayed cuts. Independent source review 和 native verification remain pending.

The predecessor prefix is `[6,3+5*b,9+5*e]`, with low cuts `[0,0,0,e]`, reflected cuts `[0,0,1-b,1-b]`, `e <= 1` 和 `b+e <= 1`. The witness `e` is the actual predecessor carry at depth3.

## Exact scalar derivation

The retained nongrowing cell has
`a=(x+lo)/10`, `hi=(x+h)/10`, 和
`y+10*(a+hi)=2*x+lo+h`, with coefficient bound18 和 binary outgoing cuts.

The copied corrected Foundation argument explicitly binds `carry p 1 = p 0 / 10` 和 bounds a growing outer output by10. Target outer12 therefore forces nongrowth.

The outer cell forces predecessor6, low1=0 和 reflected1=0. The second cell with target `7+9*b` forces predecessor `3+5*b`, low2=0 和 reflected2=`1-b`. The third cell retains exactly:

| b | c | predecessor third | actual low3 e | reflected3 |
|---|---|---|---|---|
| 0 | 0 | 9 | 0 | 1 |
| 0 | 0 | 14 | 1 | 1 |
| 1 | 1 | 9 | 0 | 0 |

The `b=0,c=1` cell would be `NgCell x 0 1 18 a h`, excluded by the copied scalar helper. The `b=1,c=0` case contradicts the original `b <= c` premise. Thus `c=b`, predecessor third `9+5*e` 和 `b+e <= 1`.

A private ordinary-kernel-decide statement verifies `NgCell 14 0 1 9 1 1`. It preserves the additional wrapped-remainder arm explicitly. This scalar cell does not assert an original196 occurrence.

## SAME actual history 和 width

The actual endpoint takes `0 < k`, a fixed witness `Canonical (orbit 196 k) d W` 和 `4 <= W`. If `W=4`, symmetry identifies columns1 和2. This contradicts `7+9*b < 9+9*c`, which follows from `b <= c`. Hence `5 <= W`.

The reused predecessor helper supplies one canonical witness at `orbit 196 (k-1)`, admissibility, predecessor width at least4, exact nextWidth equal to `W` 和 equality of every emitted column with the fixed target. The local profile applies to that witness. Its nongrowing carry yields `L=W`; no digit split, row or cut is substituted.

## Application to the preserved G14 selector

Paired selector `c7c28767845d7f6b53a56e8741fbb70a4edf7191` retains a SAME actual third predecessor at `k-3`, width `W-1 >= 4`, prefix `[12,7+9*b,9+9*c]` 和 `b <= c`. With original caller guard `k >= 4`, the new endpoint applies at time `k-3` 和 returns the fourth predecessor at `k-4`, same width `W-1`. The old selector remains unchanged. That application is described here; no separate composed theorem or native acceptance is inferred.

## Reuse 和 verification boundary

Six complete private declarations are literal copies from the documented G14 和 corrected TenTwelve sources. The three new scalar implications cover the outer12, affine second 和 affine third cells. The fourth new private declaration is the fixed wrap-corner check. Two public proofs assemble these facts 和 transport the actual witness.

Executed author checks:47 static source/API/reuse checks;456 assignments for the three new scalar implications;6 true antecedents;0 failures. These computations are diagnostic only. No old scalar census, accepted proof, original endpoint, archive validator, native process or ref action was executed.

The author checker receives `AUTHOR_INPUTS.json` 和 the preserved pure hash helper at `4cc5c178705c1e8448f573509e4ff43c80d31d61:research/checkpoints/serotine126-two-obstructions-archive-control-review/hash_and_utf8.js`. Complete code 和 outputs are saved alongside this argument.
