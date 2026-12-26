# Complete V3 neutral-channel transport and local recharge

**LEAN-VERIFIED.** This package connects the proposed neutral-wire repair to two complete original MovingWall splices. It factors the whole junction, computes the two channel carries from the actual caps, proves a local left-cap recharge for every neutral-run length, and states the remaining finite-word port conditions explicitly. The unresolved construction problem is to find caps that preserve those conditions and return to a complete source.

## Complete channel transport

Write `9^q` for a list of `q` coefficients equal to9, and define

```text
word(A,q,R) = A ++ 9^q ++ R
e = lowCarry(t,A)  = (norm 10 A (mwcU 10 (B t) (U t))).2
d = highCarry(t,R) = (norm 10 R.reverse (rightCarry t)).2.
```

The neutral channel is preserved when these **actual** binary exits satisfy `e+d=1`. The theorems `odd_raw_channel` and `even_raw_channel` factor the full original `mwNextJ` under that condition. Their namespace is `V3NeutralChannel`, and their source module is `Transport`.

| Phase | Complete output structure |
|---|---|
| Odd, input `word(A,q,R)` | Actual left port, `leftOdd`, `q` nines, `capOdd`, actual right port |
| Even, input `word(A,q+1,R++[x])` | `U(t+1)`, `leftEven`, `q` nines, `capEven`, actual even right port |

The even transition moves one neutral coefficient into the left component. Its high-side alignment retains the last normalized high-wire digit and the full reverse-cap carry. These are raw identities; accepted splice equations are conclusions only after the emitted ports match their prescribed backgrounds.

`RightCap` defines `capIn(t,R)=1-highCarry(t,R)`, proves its binary opposite-carry property, and gives specialized complete transport identities. This inlet is determined by the whole right cap. It is never a separately chosen time-dependent bit.

## One cell restored by the left cap

For any bounded prefix `P`, take

```text
A = P ++ [w,y,14],     w∈{3,12}, y∈{2,11}.
M = leftPrefix(t,P,w).
κ = lowCarry(t+1,M).
```

The Lean identities prove:

```text
lowCarry(t,A) = 1
leftEven(t,A,1,0) = M ++ [5,7,4]
lowCarry(t+1,M++[5,7,4]) = 0
leftOdd(t+1,M++[5,7,4],1) = leftOdd(t+1,M,0) ++ [10+κ,14,9].
```

Here `κ` is the actual normalization carry of the same computed prefix `M`. `recharge_counter_identity` absorbs the last9 into the neutral run and proves the exact identity for every `q`, including0. Thus one neutral coefficient consumed by the even step is restored by the odd step whenever the full cap ports permit those transitions.

## Two complete original splices

`Recharge.glued_pair` performs that gluing. Let `t` be even, let `R0=R++[x]` be a bounded nonempty right cap, and set

```text
A0 = P ++ [w,y,14]
A1 = leftEven(t,A0,1,0)
A2 = leftOdd(t+1,M,0) ++ [10+κ,14]
R1 = capNext(t,R0)
R2 = capNext(t+1,R1).
```

Its remaining cap conditions are exactly

```text
highCarry(t,R0) = 0
capPort(t,R0) = V(t+1)
highCarry(t+1,R1) = 1
capPort(t+1,R1) = V(t+2)
leftPort(t+1,(norm 10 A1.reverse 1).2) = U(t+2).
```

For every `q`, the theorem concludes both full original equations:

```text
mwNextJ(t, word(A0,q+1,R0)) = U(t+1) ++ word(A1,q,R1) ++ V(t+1)
mwNextJ(t+1, word(A1,q,R1)) = U(t+2) ++ word(A2,q+1,R2) ++ V(t+2).
```

The notation `mwNextJ(t,J)` in this display abbreviates `mwNextJ 10 (B t) (U t) J (V t) (C t)`. The first complete splice supplies the intermediate coefficient bound; it is not an extra premise. The left-channel exits1 then0 follow from the recharge shape. Both right ports and the odd left port remain visible actual-word obligations. There is no hypothesis assuming either full splice, a return, or an infinite orbit.

`Control.background_ports` verifies that the five conditions hold simultaneously for `t=0`, `P=U(0)`, `w=3`, `y=2`, and `R0=[1,13]`; its first right-cap successor is `[11,5]`. `Control.background_pair` then applies the gluing theorem to this one background-derived source for every `q`. This is a nonvacuity control for the interface, without any cap-return premise.

The source counter `q+1` is restored, but `A2` and `R2` are computed successor caps. Equality with the original caps, a finite invariant class, and a repeatable temporal cycle still require proof.

## Deeper recharge-class constraints

`RechargeClass` derives two longer source relations for arbitrary bounded upstream prefixes:

| Source suffix before an even step | Output suffix after the odd step |
|---|---|
| `[u,v,w,y,14]`, with `u∈{5,14}`, `v∈{8,17}` | `[7+κ,3,11,14,9]` |
| `[a,u,v,w,y,14]`, additionally `a∈{7,16}` | `[5+κ,8,3,11,14,9]` |

In each row `κ` is the low carry of its own complete computed prefix, as specified in Lean; the prefixes differ between the rows. The first row restores the three-coefficient recharge suffix, and the second restores the four-coefficient suffix. Preservation of the whole longer class depends on the remaining actual carry. Neither row proves that an arbitrary selected branch can occur.

`PairedPrefix` gives full even/odd splice equivalence and first-three-coefficient factorization. The second remainder inlet is computed from the literal first successor remainder. Its `actual_remainder_history` theorem ties both inlets to one complete original even splice. This prevents treating successive inlet bits as unrelated choices.

## Exact diagnostic for the specified right cap

`DerivedPacket` follows the single cap `[15,6,4,11,4,5]` with the deterministic opposed-carry rule. The initial reverse exit is1, so its low inlet is0. The first nine **right-port** conditions hold; a matching left cap is not supplied. After six cap transitions the complete cap is `[12,7,13,13,6,5]`. At phase10 it is `[9,4,10,10,3,11]`.

`packet_phase10_no_splice` proves that this phase10 source cannot satisfy an original splice for any bounded preceding word, any neutral-run length, or any successor junction. The already published terminal-tail condition rejects11 at that phase. The recursive cap function remains defined after a failed port, but later values are not asserted to represent an accepted orbit. This diagnostic concerns the specified cap only.

## Prior work and scope

The neutral normalization identity and original MovingWall splice lemmas are imported. The old carry-gauge/particle erasers remain attributed in `V3NeutralRegeneration`, [`AgentN28FourStepParticleEraser`](../../periodic/packet-erasers/four-step-particle-eraser.md), and [`AgentX29CrossPhaseEraserReservoir`](../../periodic/packet-erasers/cross-phase-eraser-reservoir.md). The earlier [`AgentW27TwelveEdgeNineRecharge`](../../boundaries/centre-renewal/twelve-edge-nine-recharge.md) is a distinct finite recharge gadget.

The deeper recharge bulk `[9,0,16,5,8,3,11,14]` is a rotation of the already catalogued clock10 band `[16,5,8,3,11,14,9,0]`: see `calculation/bands/periodic-bulk-census/census/b10_s8.txt` and the independent `calculation/bands/periodic-bulk-census/main_check/logs/bc_10_s8.txt`. Its periodicity is not a new result here. The old empty-preamble pure-background centre check does not decide arbitrary multi-band seams.

Eight modules and thirty-nine registered endpoints compile with pinned Lean4.19.0, pass independent version-matched kernel replay, and use only permitted axioms. The six contributed source modules received a separate semantic review; the gluing theorem received an independent review. Verification uses one CPU/thread and an8GiB address-space cap.

No accepted returning junction, full cap invariant, decimal Lychrel witness, general neutral-channel impossibility, or decision about196 is established. The next mathematical obligation is a source-restoring cap construction satisfying the actual five port/carry conditions above on every required phase.

The unmodified repository gate `python3 tools/verify.py --changed cf482bc48a9006c7468237f4442082f1fe72ed77` ended with `ALL CHECKS PASSED`: eight modules with accepted official independent kernel replay and thirty-nine permitted-axiom endpoint audits. The final gate reused the seven unchanged replay receipts from the preceding successful gate and freshly replayed the added instance. It took81.570seconds on one CPU with an8GiB address-space cap; peak child RSS was463524KiB. All eight final sources also received separate fresh compile/replay checks in staging. The complete gluing theorem passed an independent source semantics review.
