> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/branch16-alternative/W20Terminal53Branch16.md). The [preserved original](W20Terminal53Branch16.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Original-cap phase53 branch16 exclusion and the eleven-pair domain

Status: PENDING CANONICAL VERIFICATION.

## Formal statements

`P196.W20ScalarT240.Terminal53Branch16` contains two composition endpoints. Their hypotheses are the original `capsB width rows = true` and one independent offset `b = 0 ∨ b = 80 ∨ b = 160`.

`caps_phase53_third_ne_sixteen` concludes that the actual third coefficient at row `b+53`, index2, differs from16. Its statement contains no remaining peer-domain, boundary-bit, frozen-mask, or extra width premise.

`caps_phase53_pair_domain` places the same row's actual second/third pair, indices1 and 2, in the explicit eleven-element `pairDomain`:

| Actual second | Necessary actual third values |
| --- | --- |
| 10 | 1, 2, 4, 5, 6, 7 |
| 14 | 10, 11, 12, 14, 15 |

The domain is necessary; the statements do not claim that any listed pair extends to an accepted full cap.

## Direct composition

The existing `caps_width_four` supplies the peer theorem's width≥4 requirement. Three explicit `Fin 3` witnesses map `b+53` to the identical original row `53+80*k.val`. No equality between different unknown rows is assumed.

For an assumed actual third16, the peer theorem `OuterFourth53.caps_six_fourth_domain` is instantiated with `beta = 1 : Fin 2`. Its first conclusion is `SixFourth 1 x` for the same actual fourth coefficient. The exact definition gives x∈{11,12,13,16,17,18}, hence x≥11. Its `BoundaryBits` conjunct remains a conclusion about the actual target-row carries; the wrapper does not supply or select those carries.

This actual lower bound discharges the ordinary premise of `Terminal53PredecessorFive.caps_phase53_third_ne_sixteen_of_lower_bound`. That theorem already contains the shared-source five-cell argument proving fourth≤9 whenever third=16. The new source repeats neither the normalization argument nor the peer's53→55 arithmetic.

For the second endpoint, the accepted `OuterJoint53To61.caps_pair_domain` gives the original fourteen second/third pairs. The existing actual third bounds1..16 remove0 and 17; the new exclusion removes16. Unfolding those lists and applying propositional arithmetic yields exactly the eleven displayed pairs. No finite transition checker, prefix enumeration, solver, or propagation run is added.

## Source identities and scope

The composition pins `Terminal53PredecessorFive` blob `91be3c40860ec9d44269314ffc76103827bc0a3b` and the peer `OuterFourth53` blob `e590da25338f2229b47672628ac4614bff89fb11`. The dependency manifest also pins the peer's finite source and its `OuterThird53Ports` dependency chain. Verification status is recorded above; constructing this candidate supplies no substitute for either dependency's canonical receipt.

All conclusions preserve original row IDs53,133,213. The package does not change constructor inputs, native queries, or the active41-module gate. It provides no cap witness or decision of P196.
