> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/d5-back/REPORT.md). The [preserved original](REPORT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Original D5 shared sixth-column restriction

Status: SOURCE COMPLETE, UNCOMPILED / UNREPLAYED. Independent source/API review passed; exact review blob baf9a740372b0c413a8210da245e06fbf37a07f9. Outside the frozen23 cohort; no P196 decision.

For original capsB and independent offset b=0/80/160, assume actual48 starts with [7,12,5,10,5] and actual49 fifth belongs to {5,7}. The same original rows then satisfy actual49 fifth7, actual47 sixth5 with actualH47(6)=0, actual48 sixth11 with actualH48(5)=1.

The bounded phase47 equations first force actual47=[13,5,12,14,12,...], with actualH47(5)=0. The earlier46 edge forces second15, third6/15, fourth8/17 and fifth4/13. Its same six-cell form forces actual47 sixth at least3: source fifth4 contributes a high digit at least4; source fifth13 contributes at least3. Width5 is excluded by the actual47 scalar tail4/16/10 against12.

Writing v=actual47sixth, w=actual48sixth, c=actualH47(6), d=actualH48(6), the shared47 edge gives (v+c)/10=0 and w=(v+1)%10+(v+c)%10. The moving48 edge gives actual49fifth=w%10+(5+(w+d)/10)%10. Target fifth5/7 implies w∈{0,2,11}. The earlier bound v≥3 excludes w0/2; therefore w11, v5, c0, target fifth7 and (w+d)/10=1. Every variable denotes the same original cell or original carry on both sides of the argument.

The source adds no row-domain census, solver call, width truncation or independent-carry assumption. It excludes the target-fifth5 subcase of D5, while the target-fifth7 branch remains unresolved. Private adapters are credited to prior Terminal48Back, B14Back, C13Boundary and accepted physical modules. All six endpoint names and exact file hashes are recorded in the accompanying registry/manifest.
