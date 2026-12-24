# Preliminary fifth/sixth continuation after the three earlier profiles

Status: symbolic research only, not Lean-verified or accepted. The reviewed d054 source establishes the three first-four profiles only. No conclusion below belongs to that endpoint.

Let A denote38[6,3,17,12]/37[12,11,8,6]; B denote38[6,12,8,3]/37[12,15,13,11]; C denote38[6,12,8,12]/37[12,15,13,15]. Write s,u for actual38 fifth/sixth, and Y,Z for actual37 fifth/sixth.

From the earlier39 four-profile, y39=4 gives s1/10, with u5/14 for f13 and u7/16 for f17. y39=9 gives s6/15: f13 gives u0 when s6 and u0/9 when s15; f17 gives u2/11. The f13/u9 alternative also requires actualH38(6)=1.

## Proposed stationary37 fifth table

Each cell is (Y,H37(5)); these are paired, not independent.

| profile | s1 | s10 | s6 | s15 |
| --- | --- | --- | --- | --- |
| A | (0,1) | (5,0) | (3,0) | (7,1) |
| B | (0,0) | (4,1) | (2,1) | (7,0) |
| C | (10,0) | (14,1) | (12,1) | (17,0) |

Moving36 gives its fifth E in1/10 for A,5/14 for B,9/18 for C. In C, E9 requires fourth36=6 and actualH36(5)=0.

## Proposed sixth restrictions

A/Y5 gives sixth36 in4/13, hence Z>=3. This removes f13,s10,u5,Z2. A/Y3 gives sixth36 in2/11, hence Z>=1. This removes f13,s6,u0,Z0. Its f17,s6,u2 alternative has Z1/H37(6)=0 and is the first proposed nine-tail cut below.

B has Y>=4, removing s1 ands6. B/Y7 again gives sixth36 in2/11. For f13, u0 is excluded by Z>=1, leaving u9/Z4/H37(6)=1. For f17, u2 gives Z1/H37(6)=0 and is the second proposed nine-tail cut; u11/Z5/H37(6)=1 remains.

C/Y14 gives sixth36 in5/14 and Z<=15. It removes f13,s10,u14,Z16 and f17,s10,u16,Z17; the u5/Z12 and u7/Z13 alternatives remain. C/Y12 gives sixth36 in3/12 and Z<=13: f13,s6,u0,Z9/H6=1 remains, while f17,s6,u11,Z15 is removed, leaving u2/Z10/H6=1. C/Y17 gives sixth36 in8/17 and Z>=7. With f13, u0 is already incompatible with the stationary inverse, and u9 retains Z9/H6=0 while removing Z4. With f17, u2/Z0 and u11/Z5 are both removed. Thus C/s15/f17 is excluded if these bounds compile.

## Two generic same-row tail cuts being formalized

Proposed original-caps exclusions:
1. actual37.take6=[12,11,8,6,3,1] with actualH37(6)=0.
2. actual37.take6=[12,15,13,11,7,1] with actualH37(6)=0.

In each case the same moving36 inverse gives sixth36=2 or11. Target sixth1 excludes2 and forces sixth36=11, seventh36=9, actualH36(7)=0. Normalization gives actualL36(7)=1. Accepted MovingNineTail.moving_nine_tail_impossible at source depth7/target depth6 would contradict the actualH37(6)=0 premise. Width7 follows from WidthSix and actual37 sixth1 differing from scalar37=16/10/4. This does not assume the target carry independently: the intended callers derive it from their same37-to38 inverse.

All quotient bounds, exact prefix adapters and the stated scalar-tail bridge still require Lean source and canonical verification. No retained profile is claimed realizable.
