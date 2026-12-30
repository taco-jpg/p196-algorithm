# Original19 histories before actual20 seven-thirteen

Status: complete source; independent source review, compilation, endpoint audit 和 canonical replay pending.

## Public scope

The first endpoint uses original caps, independent b in {0,80,160}, 和 actual20.take5=[12,15,9,7,13]. It returns actual19.take5=[6,7,14,13,6] together with actual H19(4)=H19(5)=0.

The second endpoint uses actual20.take6=[12,15,9,7,13,F] with F=8,17,18 和 returns the same two zero carries with these paired alternatives:

| F | Actual19.take6 | Actual H19(6) |
|---|---|---|
| 8 | [6,7,14,13,6,4] | 0 |
| 17 | [6,7,14,13,6,8] | 1 |
| 18 | [6,7,14,13,6,9] | 0 |

No A2/B premise, width lower bound beyond original caps, or carry choice is assumed. These are necessary histories; no whole branch is excluded.

## Original19 first four coordinates

Accepted bulk heads fix original16..19 heads17,10,1,6. Accepted WidthSix supplies every depth2..6 observation.

The actual stationary19 depth2 output [12,15] forces second19=7 和 actual H19(2)=1. The same original19 depth3 recurrence then gives third19=9 or14, with actual H19(3)=1. Its depth4 output7 fixes fourth19=13, paired with H19(4)=1 when third19=9, or H19(4)=0 when third19=14.

The original18 edge into second19=7 gives second18=6 or15. Its third coordinate is3/12 when third19=9, or8/17 when third19=14.

The stationary17 second inverse gives the pair second18=6/second17=2/H17(2)=1, or second18=15/second17=7/H17(2)=0. In the first pair, the original17 third inverse forces third17>=11. The moving16 head/second equations instead force third16=0 or the correlated second16=11, third16=9, H16(3)=1 alternative. Either makes the same target17 third<=10. Thus second18=15, second17=7 和 H17(2)=0.

The moving16 second7 equation now forces third16=5/14. Its next output gives third17>=4. If third19=9, the remaining stationary17 alternatives force third18=12: third18=3 would require third17=1. But the actual stationary18 fourth equation with second18=15/third18=12 is

`(r+1)%10+(12+(r+H18(4))/10)%10=13`.

Its first summand is<=9 和 its second summand is2/3, so the left side is<=12. This eliminates third19=9. The common original19 four-prefix is therefore [6,7,14,13], with actual H19(4)=0.

This shortened original16..19 argument requires no moving-nine obstruction. Twenty-one helper declarations are copied exactly from the independently source-reviewed13994 origin; the old public cut is not imported or invoked.

## Fifth coordinate

Let v be original19 fifth 和 c=actual H19(5). The exact original carry recurrence gives

`(v+c)/10=H19(4)=0`.

The same stationary19 depth5 projection gives

`(v+1)%10+(v+c)%10=13`.

The bounds v<=18 和 c<=1, together with v+c<10, leave v=6,c=0. The v=9 crossing is retained until the displayed equation rejects it. The original full row supplies both the depth4 carry 和 depth5 inlet; neither is a selected scalar inlet.

## Sixth coordinate

Let g be original19 sixth 和 c=actual H19(6). Actual H19(5)=0 gives g+c<10. The original19 fifth6 consumes incoming low carry1, so the low carry before sixth is0. The actual stationary19 depth6 output is

`g%10+(g+c)%10=F`.

Both modulo terms normalize under the proved bounds, leaving 2*g+c=F. The bounded bit c gives exactly (F,g,c)=(8,4,0),(17,8,1),(18,9,0). The coefficient9 case is retained as the final necessary history.

## Dependency 和 source identity

Only PrefixWindowCaps, ExceptionalHead, WidthSix 和 JointPhysical are imported. All four are existing accepted foundations. The copied helper origin13994 is an attribution source only, with final54ae 和 independent11d88 review; its pending native status is not transferred as acceptance.

The source contains21 exact copied private declarations, two new scalar inverses, one adapted private original-row core 和 two public actual-row adapters. HELPER_IDENTITY.json hashes every complete declaration. The initial immutable cf658 source differs only by absence of the two endpoint print directives; it remains historical. No proof body changed between that draft 和 the packaged source.

Canonical source: lean/P196/W20ScalarT240/Terminal20SevenThirteenEarlier.lean.
Canonical registry: lean/registry.d/W20Terminal20SevenThirteenEarlier.json.
Canonical report: reports/W20Terminal20SevenThirteenEarlier.md.
Supporting packet: research/checkpoints/494839-predecessor66/phase20-seven-thirteen-earlier/.

## Verification limits

Exact source/readback, complete helper comparison 和 lexical checks were performed. No compiler, proof evaluator, solver, census, endpoint audit or canonical replay was run. No archive, cache, ledger, frozen cohort, gate configuration or ref was changed.
