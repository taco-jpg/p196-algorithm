# Stationary seam obstructions

- P29SeamCycle (exact blob e8dad564bc835ea6e53378289da61dbc9d751f6d), standalone Lean 4.19.0: `no_stationary_terminal` rules out stationary temporal-periodic connectors/caps at any temporal multiple of the observed 11-clock P29 Opp9 seam, for all spatial widths. Finite original local port/delay equations, base11→22 graph and fixed22→22 certified rank/map; phase0 and phase8 force opposite ports, with three intervening growth clocks so real even terminal parity forces matched ports in one of those phases. Moving/nonperiodic seams are not excluded. Use the known genuine P29 exterior relation to instantiate its hypothesis; no general seed theorem.
- StationaryZeroWallHead (exact blob e055f770e0e28d1e48733459d03a65c28cfb9f32) proves original local flat/growth head equations adjacent to last virtual zero and mature FFFGFF genuine growth. These are physical local constraints for stationary zero-left moving-wall analysis; do not infer all-width nonexistence of the reflected wall without its missing complete bridge.

Both modules independently strict-compiled and official lean4checker exit0, standard propext/Quot.sound (one endpoint axiom-free). Exact original sources. No decimal Lychrel existence proof yet.

- ZeroFrontRetreatBudget (exact blob a4d9c34d2df6c4c050291a8174f40190b08dd84a): original local Front formulas and credit potential give `4*r + credit(y) ≤ (1−g) + credit(x)`; cyclic sum bounds retreats by one per four flat clocks. Independent strict Lean 4.19.0 and official lean4checker exit 0; four endpoints, only propext and Quot.sound. This is a retreat budget, not a complete physical reflected-wall exclusion or a seed proof.

## T12 cyclic zero-front no-retreat

Exact original modules `MovingHeadCycle`, `MovingHeadCyclePeriodic`, `MovingHeadCycleData0/2/3`, `NoT12MovingFront` all independently strict-compiled and official lean4checker exit 0 sequentially. The final `no_T12_moving_front` uses original physical Walk Move and the true periodic GFFF calendar, excludes any positive retreat for arbitrary spatial width via projection to a four-coefficient temporal prefix. The three distinct shift data modules cover all rotations beginning just after a retreat. Only propext, Classical.choice, Quot.sound. This is a cyclic local zero-front result, not full nonexistence of a Lychrel seed or an obstruction to other clocks.
