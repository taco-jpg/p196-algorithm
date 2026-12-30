> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/b14-earlier-window/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# B14 earlier-window source packet

Status: SOURCE REVIEWED; COMPILATION, OFFICIAL REPLAY AND AXIOM AUDIT PENDING

This separate packet contains [Terminal48B14HeadProfile.lean.txt](Terminal48B14HeadProfile.lean.txt), [Terminal43B14Control.lean.txt](Terminal43B14Control.lean.txt), and [Terminal42B14Boundary.lean.txt](Terminal42B14Boundary.lean.txt). Its registry preview is [REGISTRY.json](REGISTRY.json); [REPORT.md](REPORT.md) states the exact scope.

## Symbolic head9 inverse and dual boundary

Write source45=[9,a,z,x] and c=actualH45(4). Its clock-zero head equation forces H45(1)=0. The next equation15=(a+1)%10+(a+H45(2))%10 forces a7 and H45(2)=0. Target third6 or15 then gives (z,H45(3))=(3,0) or(7,1). Target fourth4 or13 yields exactly:
(z,x,c)=(3,2,0),(3,6,1),(7,12,0),(7,16,1).
These are symbolic consequences of the actual partial edge, not independently chosen carries.

For the last branch, write actual44=[3,a,b,c,d,...] and k=H44(5). Bounded reverse carries give a6/15, b1/10, c6/15. If c15, the high digit is at most6 and the low digit at most9, contradicting target fourth16. If c6, its low exit before d is0. The equation16=d%10+(6+(d+k)/10)%10 forces d9,k1. The same full source thus has coefficient4=9,L44(5)=0,H44(5)=1. The inverse45 supplied actualH45(4)=1. Accepted MovingNineTail dual on the true full edge44 concludes False. Both source endpoint carries must equal their own scalarCarry; no assumption about that scalarCarry is added.

## One new complete edge

The row123 predecessor was derived by digit/carry inversion of the already saved complete row124. Its normalizations are:

- low digits [1,3,1,1,0,1,1,3,1] followed by fourteen1s; exit1;
- aligned high digits [2,3,0,1,0,0,1,4,2] followed by fourteen1s; exit1.

Their sum is exactly row124=[3,6,1,2,0,1,2,7,3] followed by fourteen2s. The stationary scalar coefficient is2, matching the actual next scalar. The Lean statement records the full edgeB23 123 equality and both complete normalization pairs, then directly composes the unchanged nine-edge theorem. No saved source or old closed proof body is replaced.

## First earlier actual-cap obstruction

At original42 the accepted outer head is4, clock1, advance0. For source [4,a,z,x] and its actual suffix c, let H3=(x+c)/10, H2=(z+H3)/10, H1=(a+H2)/10. All three are binary. Target second12 gives a8/17; target third10 gives z2/11. Therefore the aligned high digit (z+H3)%10 is at least1, so target fourth is at least1. The actual-cap wrapper uses the same source prefix and suffix inlet through the public PrefixWindowCaps projection. It excludes actual43.take4=[11,12,10,0] independently at43,123,203.

This rules out embedding the displayed row123 in a full original cap. It does not imply that every B14/head9 history fails. No earlier40/41 extension, target53 lower-bound theorem, native construction, or P196 verdict is claimed.

## Reuse and status

Direct pending sources: Terminal48B14Head87eed, Terminal44B14Boundaryecde. Their existing B14Back05201 dependence remains explicit. Accepted MovingNineTailbb385 is reused with its exact dual signature. PrefixWindowCaps4e9b, JointPhysical436c, HeadDomains4ff2, WidthFive8323, and Specde735 supply original definitions/API. Private helper copies retain the exact attributed bodies.

Only the one newly displayed full edge and known fixed exterior ports have new closed decision statements. All new inverse/obstruction arithmetic is symbolic omega. There was no compiler/checker invocation, constructor/census/solver query, active-ref mutation, or frozen18/23 change while preparing this packet.

Root’s exact source/API reviews are preserved in [PROFILE_CONTROL_REVIEW.json](PROFILE_CONTROL_REVIEW.json) and [BOUNDARY_REVIEW.json](BOUNDARY_REVIEW.json). [MANIFEST.json](MANIFEST.json) binds their immutable blobs and every sibling file. Source review is distinct from canonical acceptance.
