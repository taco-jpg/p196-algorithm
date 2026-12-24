# Original-cap phase53 exclusions and the remaining pair domain

Status: COMPLETE SOURCE DRAFT; DEPENDENCY/COMPILER/REPLAY/AUDITS PENDING.

The module `P196.W20ScalarT240.Terminal53CarryDomain` contains three registered endpoints. It uses the original `capsB width rows = true` predicate and independently indexed offsets `b = 0 ∨ b = 80 ∨ b = 160`. It introduces no periodic identification of rows or suffix carries.

`caps_phase53_third_ne_one` combines the same actual row's zero high-port law from owner4363's `OuterThird53Ports` with the source-reviewed moving-nine obstruction. `caps_phase53_third_ne_sixteen` uses the corresponding one high-port law and the dual obstruction. These exclude the actual coefficient values1 and16. They do not exclude all coefficients congruent to those values modulo10; values6 and11 remain in the final domain.

`caps_phase53_pair_domain` combines both exclusions with the existing joint-pair predicate and the existing1..16 bound. The remaining (second,third) pairs are
`(10,2),(10,4),(10,5),(10,6),(10,7),(14,10),(14,11),(14,12),(14,14),(14,15)`.
There is no new finite transition census in this composition.

The exact source is Git blob `cba35b42333de78c31546863bf06d91c5bbf542c`, retained from checkpoint `138722d4f3a8fb3c2309cebeb44d4da7393d0c8b`. The original Ports proof and actual-cap adapter are credited to4363; the computable-instance repair and integration recovery preserve their mathematical statements. The moving-nine induction and its original-cap consumers belong to the494839 research lane. Existing `JointPhysical`, `Tail` and accepted joint support are reused.

Both the recovered Ports source and the new carry consumers require their actual canonical compile/replay/axiom audits before these endpoints become established results. The combined source stage imports neither `OuterJoint53Bits` nor `OuterFourth53`. It supplies no cap witness, no connection to the ordinary196 orbit and no resolution of P196.
