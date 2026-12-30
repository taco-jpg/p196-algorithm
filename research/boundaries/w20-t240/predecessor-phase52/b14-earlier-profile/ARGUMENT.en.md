> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/b14-earlier-profile/ARGUMENT.md). The [preserved original](ARGUMENT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Shared original43/44/45 profile

Under original capsB, separate b=0/80/160, and actual48.take5=[7,12,5,1,14], write Q=rows[b+43], R=rows[b+44], S=rows[b+45], hj=highCarry(b+43,Q,j).

| Q.take4 | R.take4 | S.take3 | h3 | h4 |
|---|---|---|---:|---:|
| [11,12,10,5] | [3,6,1,11] | [9,7,3] | 0 | 0 |
| [11,12,14,10] | [3,6,10,2] | [9,7,3] | 1 | 1 |
| [11,12,14,15] | [3,6,10,11] | [9,7,3] | 1 | 0 |
| [11,12,10,2] | [3,6,1,6] | [9,7,7] | 0 | 1 |
| [11,12,10,7] | [3,6,1,15] | [9,7,7] | 0 | 0 |
| [11,12,14,12] | [3,6,10,6] | [9,7,7] | 1 | 1 |

These are necessary cases, not realizability claims. A separate three-edge theorem can remove one case without changing this statement.

## Exact equations

Existing Head45EarlierSeconds gives Q[1]=12 and R[1]=6; accepted heads give Q[0]=11 and R[0]=3. Existing B14HeadProfile gives S.take3=[9,7,p], p=3/7.

Write Q.take4=[11,12,a,x], R.take4=[3,6,z,w], c=H43(4), d=H44(4). Division is natural-number division.

```text
43:
6 = 3 + (12 + (a+(x+c)/10)/10)%10
z = (a+1)%10 + (a+(x+c)/10)%10
w = (x+(a+1)/10)%10 + (x+c)%10

44:
7 = z%10 + (6+(z+(w+d)/10)/10)%10
p = (w+z/10)%10 + (z+(w+d)/10)%10
```

The actual moving44 equations give z=1/10. For p3, w2/11; for p7, w6/15. The stationary43 equations then give (a,z,H43(3))=(10,1,0) or(14,10,1), with the same-source recurrence H43(3)=(x+c)/10. Also w=(x+1)%10+(x+c)%10. Splitting the binary quotients yields eight algebraic cases.

Existing Terminal42B14Boundary excludes Q.take4=[11,12,10,0]. The new first endpoint excludes Q.take4=[11,12,14,17]: actual42 source [4,A,Z,X] toward [11,12,14,w] forces A8/17 and Z6/15. Its target fourth is
(X+(Z+A/10)/10)%10 + (Z+(X+c42)/10)%10.
The first digit is≤9; the second is≤7 because (X+c42)/10 is a bit. Thus w≤16.

## Physical scope

Stationary43 uses the actual4→4 projection; moving44 uses actual4→3. Adjacent edges share the same original rows. Each inlet is its own source's omitted-suffix normalization carry. No80-period row identification or scalar specialization is used.

Pending imports are Head45EarlierSeconds1b1f595ae944330835551afe793ff04963df7184, B14HeadProfileaecd5303a9b7d0dbc8b942fa8f863b33108dfe71, and Terminal42B14Boundarye785b2e071824106ea2b05fc562f85a04a510c19. Accepted projection/head/width facts are reused unchanged. Private list/output helpers are attributed; the high-carry recurrence is copied unchanged from accepted MovingNineTail/JointPhysical.

No new census, solver, native query, or nine-tail induction occurs. The only closed decisions are existing port values at the three offsets. This candidate is separate from frozen18/23; compilation, official replay, and axiom audit remain pending.
