# Paper-proof automaton-family audit

## Scope and outcome

This is a statement-level coverage audit of the 33 paper-bearing result notes in the Agent10, Agent12, Agent13, Agent14, Agent16 and Agent19 families selected below. It compares their actual hypotheses and conclusions with existing Lean declarations and registry entries. The checkout was at `526e57884c06edb56e41608efc1e07f13f711e6c` when this report was written. This report adds no Lean theorem, does not replay the verifier, and does not change any registry or earlier coverage claim.

**At the initial audit, no whole selected result note was confirmed to have complete existing formal coverage. The live rows below incorporate subsequent conversions and distinguish mathematical statements from incidental numerical controls. Four initially had substantial, specifically identified partial coverage:** `Agent14ComplementTwist`, `Agent14ParityFlip`, `Agent19FiniteCorePumping` and `Agent19SharpCycleBudget`. Several others can reuse the already formalized decimal first-coordinate automaton, but the requested theorem is not an existing consequence merely by matching a project name. The rows marked **open** below mean that no complete statement-level match was confirmed in this audit; they are not a proof that no useful lemma exists anywhere in the repository.

The selection excludes the seven computed-only notes `Agent10Base1286NeutralCycle`, `Agent10Base146NeutralCycle`, `Agent10Base50NeutralCycle`, `Agent10E2P24UniformCones`, `Agent10F2G01OddExponentCounterexample`, `Agent14CarryHammingRadius3` and `Agent14HammingFourCarryRigidity`. It also excludes `Agent16F2ZeroPartnerReset`, which is already handled by [PaperZeroPartnerReset](../../results/automata/carry-transducers/zero-partner-overflow-one-carry-reset.md). Computational controls embedded in a selected paper note are distinguished from its mathematical theorem throughout this report.

## Confirmed reusable formal results and their limits

### Decimal first-coordinate semantics: F1Semigroup

The [F1Semigroup registry](../../lean/registry.d/F1Semigroup.json) registers `F1.LangB_iff`, `F1.reachable_relations_434`, `F1.minimal_dfa_241_spec`, `F1.recurrence_n`, `F1.initial_values`, `F1.power_closure` and related endpoints. In [F1Core.lean](../../lean/P196/F1Semigroup/F1Core.lean), the actual transition is

```text
1 <= x,y <= 18,
exists h < 2, (x+h)/10 = g,
y = x%10 + (if g=1 then 1 else (x+h)%10).
```

`F1.Lang w` asks for a **closed walk** labelled by `w`. `F1.LangB_iff` connects the Boolean relation computation with that walk specification. `F1.power_closure` proves that `w^k` has a closed walk if and only if `w` does, for positive `k`. The helper `F1.tab_correct`, in a registered module, already proves the finite edge table agrees with the displayed arithmetic relation.

This is a good starting point for the first-column parts of the Agent12 claims. It is not an all-base automaton, a higher-column transfer, a weighted count of carry histories, or a theorem about reachable neutral exterior accepting cuts. In particular, existentially hiding `h` in `F1.Step` loses the multiplicity needed for the `4^k` and transfer-matrix counts.

There is a further domain difference for `Agent12RootFactorBasis`: that note uses **open paths on coefficients 0 through 18**, whereas the formal F1 language uses **closed walks on 1 through 18**. `PaperRootFactorBasis` now explicitly proves the zero-state behavior and positive-edge/path correspondence, distinguishes the two languages, and completes the source open-path factor theorem. Its coverage comes from that complete bridge and subset-pair argument, not from treating the older DFA or power-closure theorem as the same statement.

### Stored lattice complement tables: K1Finite / K1Twist

The [K1Finite registry](../../lean/registry.d/K1Finite.json) and the scope statement in [K1Twist.lean](../../lean/P196/K1Finite/K1Twist.lean) give a precise partial match to the Agent14 complement claims. For each of `rec0`, `rec1`, `rec2` and `p12m9`, the registered endpoints include a shape theorem, a theorem for each start-phase scan table, and an all-positive-advance no-complement theorem:

```text
K1Twist.rec0_no_complement_all_d
K1Twist.rec1_no_complement_all_d
K1Twist.rec2_no_complement_all_d
K1Twist.p12m9_no_complement_all_d
```

Their conclusion is about the stored coefficient rows: for every start phase and every positive advance with even cumulative overflow `G`, the row shifted by `G/2` has at least one complement mismatch. The finite scans also verify the published minimum mismatch counts 16, 16, 39 and 7, and the periods 80, 80, 192 and 72. The all-advance conclusion includes a proved periodic reduction; it is not just a finite search.

The start-phase tables, such as `K1Twist.rec0_t0_table`, record the odd-`G` complement coincidences at advances 18 and 62 within one scan period. The file explicitly does **not** prove the physical center-to-row comparison implication, steady-carry compatibility, or the odd-`G` reduction for every positive advance. Those are real remaining obligations for the two source reports.

The local complement identity in the last part of the complement report is separately reusable from `P196.PaperCarryCentralizer.complement_column` and `P196.PaperCarryCentralizer.norm_complement`, registered in [PaperCarryCentralizer.json](../../lean/registry.d/PaperCarryCentralizer.json). This does not by itself supply the physical center bridge.

Two tempting matches are not matches. `K1Charges.classify_b10_M11_m3`, `classify_b10_M33_m2` and `classify_b10_M9_m3` classify homogeneous cyclic charges in different parameter settings; they do not prove the 297-value inhomogeneous map of `Agent14ChargeSaturation`. The separate `Agent14.Carryfree` theorems in [Agent14CarryfreeSaturation.lean](../../lean/P196/CarryfreeSaturation/CarryfreeSaturation.lean) concern ordinary carryfree predecessor classes in the spectral-coordinate paper, also a different statement. Likewise, K1Kernel's one-coefficient-cell finite checks do not classify a one-bit perturbation of an entire two-sided carry itinerary in all bases.

### Carry pumping and ordinary-step soundness

The registered [MovingWall](../../lean/registry.d/MovingWall.json) modules already contain the general lemmas `MovingWall.norm_carry_mono`, `MovingWall.norm_carry_idem` and `MovingWall.norm_rp_idem` in [Norm.lean](../../lean/P196/MovingWall/Norm.lean). These are proved helpers in a registered module, not separately listed registry endpoints. They establish monotonicity of the bit-carry map, its idempotence, and normalization of arbitrary repeated blocks after the entry copy. `MovingWall.digits_mwtm` gives canonical digits for that framework's own template.

Existing registered ordinary-step/cycle endpoints include `MovingWall.mwedgeOK_sound`, `MovingWall.mwedge_step`, `MovingWall.mwchain_run`, `MovingWall.lychrel_of_mwcycle`, and the MultiCounterJunction endpoints `stepAligned_sound`, `medge_step`, `mchain_run`, `lychrel_of_mcycle`, `transducer_sound`, `semigroup_power_lift`, `idempotent_lift` and `lychrel_of_quotient_vass`. See [Step.lean](../../lean/P196/MultiCounterJunction/Step.lean), [Cert.lean](../../lean/P196/MultiCounterJunction/Cert.lean), [Transducer.lean](../../lean/P196/MultiCounterJunction/Transducer.lean) and the [MultiCounterJunction registry](../../lean/registry.d/MultiCounterJunction.json).

These facts justify reusing the normalization and iteration machinery for `Agent19FiniteCorePumping`. They do not certify the exact finite-core checker in that report. The missing statement must connect its two commuting-strip alternatives, its phase/core update and its concrete nonpalindromic guard to an ordinary reverse-and-add step on the report's actual palindromic coefficient template. A theorem for a different template is not that adapter.

### Sharp prefix reserves: Agent205InterfaceGrowth

The existing project `Agent205InterfaceGrowth` in [registry.json](../../lean/registry.json) registers the following declarations from [CyclicGuards.lean](../../lean/P196/CyclicInterfaceGuard/CyclicGuards.lean):

```text
Agent205.CyclicGuards.reserve_le_iff
Agent205.CyclicGuards.initial_reserve_iff
Agent205.CyclicGuards.cyclic_bounds_iff_nonnegative
Agent205.CyclicGuards.constant_threshold_iff
Agent205.CyclicGuards.every_traversal_guard
Agent205.CyclicGuards.two_coordinates_iff
Agent205.CyclicGuards.natural_bounds_iff
```

These are a direct match to the prefix-minimum arithmetic inside `Agent19SharpCycleBudget`. In particular, `initial_reserve_iff` makes the reserve equivalent to all source guards over a first lap, and `every_traversal_guard` propagates the guards through every lap when the total increment is nonnegative. Taking the threshold function constantly `2m` recovers the unrounded reserve `2m - min(prefix)`.

The report additionally restricts the initial gap to a specified congruence class and gives the least compatible value using a ceiling. No matching phase-rounding/minimality endpoint was confirmed. The connection from an accepted finite-core checker cycle to these scalar guard hypotheses also remains to be supplied. The source guards range over sources of edges, not an additional endpoint after the lap; that distinction matters when identifying the reserve.

## Agent10: five period-two neutral exterior claims

All five statements quantify over the actual canonical-root neutral-band exterior graph. None is established by a base-10 first-coordinate closed-walk theorem alone.

| Source | Paper statement being audited | Coverage and remaining obligation |
| --- | --- | --- |
| [Agent10F2G01InfiniteFamily.md](../nondecimal/period-two-exteriors/period-two-overflow-01-infinite-exterior-family.md) | For every `k >= 1`, base `3*2^k - 4` has the explicit `g=01` neutral exterior cycle, reached after `k+1` spatial columns, with the stated parity-dependent accepting cut. | **Open.** Need the explicit path, its canonical-root entry and accepting-cut/cycle verification uniformly in `k`. This is an exterior theorem, without a center or Lychrel claim. |
| [Agent10F2G01LinearDecision.md](../nondecimal/period-two-exteriors/period-two-overflow-01-linear-state-decision.md) | For every base, the affine-column BFS decides neutral `g=01` exterior acceptance with at most `8b+1` reachable states and at most four candidates per state. | **Open.** Need a complete semantic successor enumeration, the reachable-state bound and sound/complete reachability decision. General finite-graph infrastructure does not prove these bounds. |
| [Agent10F2G01Mod3.md](../nondecimal/period-two-exteriors/period-two-overflow-01-mod-three-obstruction.md) | Bases `b = 1 mod 3` have no reachable neutral accepting cycle at any width, using the cut charge `y-l1+h0-h1`. | **Open.** Need the cut-charge invariant from the actual root and its incompatibility with each accepting-cut type. |
| [Agent10F2OddBaseG01.md](../nondecimal/period-two-exteriors/period-two-overflow-01-odd-base-obstruction.md) | No odd base `b >= 3` reaches a neutral accepting cut for `g=01`, at any width. | **Open.** Need the all-base one-carry invariant and proof that the accepting loops are inaccessible. |
| [Agent10G01SharpWidth.md](../nondecimal/period-two-exteriors/period-two-overflow-01-sharp-width.md) | First accepting width `m >= 2` implies `b <= 3*2^(m-1)-4`; equality is attained at every width. | **Open.** Need the width-dependent lower/upper argument on the reachable graph, including firstness of the equality-family witness. The infinite-family construction alone would not prove sharpness. |

## Agent12: nine root-language and transfer claims

Three of these have their proof in the result note itself rather than a separate report. Those rows link to that actual source.

| Source | Paper statement being audited | Coverage and remaining obligation |
| --- | --- | --- |
| [Agent12AdjacentOnesFamilyNoGo.md](../obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md) | Decimal `g=(11 0^r)^k`, `r,k >= 1`, has no reachable spatial directed cycle; the only root-cycle case `r=3` is removed by six columns. | All-r,k six-column and reachable-cycle exclusion converted by PaperAdjacentOnes, including source partner-digit quotient completion and the exact carry-to-graph bridge. PaperAdjacentCounts completes the exact 2^k root-history count at r=3 and zero otherwise, with full carry multiplicities and constructive source-model round trips. |
| [Agent12FifthColumnAllK.md](../obstructions/overflow-schedules/repeated-11000-fifth-column-obstruction.md) | For `g=(11000)^k`, the first five spatial histories number zero for odd `k` and `2*6^(k/2)` for even `k`, via the stated three-state weighted SCC. | Complete arbitrary-k fifth-column history count and trace formula: PaperAdjacentTransferCounts. Exact count is zero for odd k and 2*6^(k/2) for positive even k. Eight distinct recurrent local realizations derive the 3-by-3 matrix and its characteristic polynomial. Literal source and actual-TStep histories are counted with exact round trips; five-column prefixes exist exactly for even k. Separate full-graph/SCC census totals are not claimed.
| [Agent12ForbiddenNecklaces32.md](../../results/automata/root-languages/forbidden-cyclic-factors-necklaces-to32.md) | A closed decimal first-column root trajectory cannot contain the cyclic factors `1101` or `11001`. | **Converted mathematical claim:** PaperRootRun proves exact periodic extension of the canonical-root TStep column and excludes both factors at every cyclic start, including boundary-crossing factors. Zero coefficients are allowed. The separate necklace census through period 32 remains a computational control. |
| [Agent12FourthColumnAllK.md](../obstructions/overflow-schedules/repeated-11000-fourth-column-transfer.md) | For `g=(11000)^k`, four-column histories equal `4^k+(4+2 sqrt(10))^k+(4-2 sqrt(10))^k`; the eight-state transfer has characteristic polynomial `x^5(x-4)(x^2-8x-24)`. | Complete arbitrary-k fourth-column history count and trace formula: PaperAdjacentTransferCounts. Literal carry histories, exact temporal splitting/gluing, 80 distinct recurrent edges, derived 8-by-8 weights, characteristic polynomial, duplicate-free enumeration and source/TStep packing bridges are verified. The closed formula uses the exact integer sequence T_0=2,T_1=8,T_(k+2)=8T_(k+1)+24T_k. Transient/SCC census totals and a real-radical library formalization remain outside scope.
| [Agent12RootFactorBasis.md](../../results/automata/root-languages/complete-decimal-forbidden-factor-basis.md) | The listed 13 words are the complete substring-minimal dead-word basis at all lengths for open root paths on coefficients `0..18`. | **Complete mathematical theorem in PaperRootFactorBasis.** Exact actual19-state semantics and explicit F1 comparison; all42 subset-pair states reached and closed; exactly8 killing edges and21 acyclic-core states; rank-derived complete enumeration; all proper-factor minimality and arbitrary-word iff; actual cyclic-column avoidance. The separate Aho/necklace computational census is not included. |
| [Agent12RootRunObstruction.md](../../results/obstructions/root-schedules/two-overflows-zero-run-bound.md) | For any base, a canonical-root overflow prefix `11 0^r1`, `r >= 1`, is impossible when `b > 2^(r+1)`. | **Converted:** PaperRootRun derives both initial triples and the exact all-base recurrence from the existing TStep, proves the bound for every r, the fixed base-at-least-17 corollary and the sharp base-16 root column. No full-SCC or finite control count is claimed. |
| [Agent12SixthColumnNoGoAllK.md](../obstructions/overflow-schedules/repeated-11000-sixth-column-obstruction.md) | `g=(11000)^k` has no closed six-spatial-column path for any positive `k`, hence no reachable spatial SCC cycle. | Full unbounded-k six-column impossibility and reachable-cycle consequence converted by PaperAdjacentOnes, using complete actual transfer enumeration and checked rank certificates. Finite census totals remain separate. |
| [Agent12ThreeColumnAllK.md](../obstructions/overflow-schedules/repeated-11000-three-column-rigidity.md) | `g=(11000)^k` has exactly `4^k` first-three-column histories, with the three stated coefficient blocks and free outgoing-carry pattern. | Complete all-k theorem: PaperAdjacentCounts adds bidirectional temporal gluing, exhaustive injective carry encodings, the exact duplicate-free 4^k count and constructive source-model round trips. |
| [Agent12TripleOnesRoot.md](../obstructions/overflow-schedules/repeated-triple-overflow-root-obstruction.md) | Decimal `g=(111 0^r)^k` has closed first-column histories exactly for `r=4`, then exactly `4^k` of them. | **Converted:** PaperTripleOnes proves the full run-length classification, the forced coefficient itinerary, fifth-zero impossibility, and an injective complete encoding by 2k free carry bits. A duplicate-free exhaustive enumeration has length 4^k precisely for r=4 and zero otherwise. Carry histories retain every actual high carry, and existence is equivalent in both directions to the original CanonicalRootColumn relation. No rotational quotient, higher-column SCC, complete exterior, or finite-control census is claimed. |

The proof-bearing code accompanying the three note-only sources is respectively `calculation/decimal_frontier/lattice_formats/code/agent12_forbidden_necklaces.py`, `calculation/decimal_frontier/exterior_census/py/decimal_forbidden_factor_basis.py`, and `calculation/decimal_frontier/lattice_formats/code/agent12_root_obstruction.py`. Executable claims in those files are not themselves Lean coverage.

## Agent13: four ternary substitution obstructions

All four use the substitution `0 -> 01`, `1 -> 02`, `2 -> 00`, together with an injective coefficient coding and explicitly aligned factor windows. A generic transducer theorem does not establish the factor enumeration or the necessary cropped-window implication.

| Source | Paper statement being audited | Coverage and remaining obligation |
| --- | --- | --- |
| [Agent13TernaryNeutralClosure.md](../automata/ternary-centres/ternary-automatic-centre-neutral-case.md) | Decimal injective source coding containing coefficient 9: no overflow-one update of a length-16 source factor yields an aligned injectively coded length-6 target factor, for all allowed shifts and contexts. | **Open.** Need exact factor sets, entrance/context completeness and certified finite cases connected to the ordinary column update. |
| [Agent13TernaryOverflowObstruction.md](../automata/ternary-centres/ternary-automatic-centre-overflow-obstruction.md) | In every base, an injective coding by three nonneutral coefficients cannot update an aligned length-8 source factor to a length-6 factor under overflow one. | **Open.** Need the nonneutral carry-reset abstraction, completeness of the five order partitions, and finite local contradiction connected to that abstraction. |
| [Agent13TernaryP8PhaseReturn.md](../automata/ternary-centres/ternary-automatic-centre-eight-step-return-obstruction.md) | With decimal overflow `10101010`, a length-32 injective source factor cannot return to the aligned injective length-28 factor language after eight steps; intermediate words are unrestricted. | **Open.** Need the eight-step cropped-window necessity bridge and the exceptional-table exhaustion. A one-step closure obstruction is insufficient. |
| [Agent13TernaryP8Rotation.md](../automata/ternary-centres/ternary-automatic-centre-complementary-rotation-obstruction.md) | The analogous eight-step impossibility for overflow `01010101`. | **Open.** Need the rotated phase/cropping bridge and its separate exceptional tables. It is not the same finite case list as the previous row. |

## Agent14: five charge, symmetry and rigidity claims

| Source | Paper statement being audited | Coverage and remaining obligation |
| --- | --- | --- |
| [Agent14ChargeSaturation.md](../boundaries/complement-compatibility/complemented-centre-modular-feasibility.md) | For rec0/rec1 complementary centers of every half-width at least three, the three necessary mod-3/9/11 charges are jointly feasible; the explicit `(u,v,2r)` map covers all 297 residue triples. | **Converted mathematical claim:** PaperChargeSaturation proves explicit surjectivity over all integer target triples, then constructs the literal legal mirrored source/target words for every half-width >=3 and arbitrary compatible exterior prefixes. Exact whole-word sums, alternating charge, lengths and center parity are proved. Scope remains modular feasibility only; no trajectory or finite-control count is claimed. |
| [Agent14ComplementTwist.md](../boundaries/complement-compatibility/parity-preserving-complement-return-obstruction.md) | The four stored lattices admit no parity-preserving physically aligned complement return at any positive time advance, start phase or finite core width. | **Partial.** `K1Twist.*_no_complement_all_d` proves the exact all-advance row-mismatch conclusion; the start-phase tables prove the published counts. The physical-center-to-row implication remains. The local complement normalization identity is separately formalized by PaperCarryCentralizer. |
| [Agent14OneCarryFlipRigidity.md](../periodic/carry-rigidity/p8-m20-one-flip-carry-rigidity.md) | For rec0/rec1, no all-base solution changes exactly one bit of the full two-sided period-8 carry itinerary. | **Open.** Need the affine congruence/CRT exclusion for all 640 one-bit cases plus its return-system semantics. The finite one-coefficient K1Kernel checks are different. |
| [Agent14P8FixedCarryRigidity.md](../periodic/carry-rigidity/p8-fixed-carry-base-rigidity.md) | Keeping the full rec0/rec1 or rec2 carry itinerary fixes the integer base uniquely to ten. | **Open.** Need the fixed-carry affine return system, invertibility and base-excluding carry inequalities. PaperRootedSymmetry classifies a different state-conditioned digit-permutation question on stored decimal exteriors. |
| [Agent14ParityFlip.md](../boundaries/complement-compatibility/parity-changing-centre-complement-classification.md) | Complete all-positive-advance parity-changing coefficient and steady-carry alignment: rec0/rec1 have the specified 18/62 classes modulo 80; rec2 and p12m9 have none. | **Partial.** The `K1Twist.*_t*_table` endpoints certify the finite odd-`G` coefficient coincidences. Missing are odd-`G` all-advance reduction, steady-carry glides and the physical alignment bridge. The report does not assert existence of an actual center. |

## Agent16: eight all-base root and diagonal claims

These exclude the already formalized zero-partner-reset note. The general reset endpoints can support local pruning in this family; they do not identify all roots or prove graph acyclicity.

| Source | Paper statement being audited | Coverage and remaining obligation |
| --- | --- | --- |
| [Agent16DiagonalInteriorDead.md](../obstructions/overflow-schedules/power-of-two-diagonal-cut-no-edge-family.md) | For every `r >= 4`, base `2^(r+1)` and word `1 0^r11 0^(r+1)`, the explicit `8(r-2)` interior cuts have no outgoing edge. | **Open.** PaperZeroPartnerReset supplies useful local reset bounds, but the parametrized cuts and their forced carry propagation still need proofs. The source does not claim those cuts exhaust all reachable states. |
| [Agent16F2Base4RootClassification.md](../nondecimal/rooted-exterior-schedules/overflow-101100-root-classification.md) | For all six rotations of `101100`, a closed first root column exists exactly in bases 4, 5 and 6, with the stated four carry assignments. | Complete primitive six-step root theorem as the k=1 specialization of PaperRepeated101100: exactly four carry histories in each of bases 4,5,6, none otherwise, every cyclic phase and all printed coefficient trajectories. No spatial SCC conclusion is inferred.
| [Agent16F2ExactIntervalPreimage.md](../automata/exterior-position/integer-interval-backward-feasibility.md) | The backward interval algorithm exactly characterizes finite temporal paths for any base, overflow word and exact cut; an empty domain excludes a closed outgoing edge. | **Complete mathematical theorem in PaperIntervalPreimage.** Exact low/neutral/high affine pieces, both carries, normalized separated integer unions, every suffix trajectory iff, and full-domain emptiness iff are proved. The original all-base LocalStep equivalence and actual TStep/PositionEdge exclusions retain all source cuts. Nonempty relaxed domains still do not guarantee cyclic closure. Numerical demonstrations and observed component-count bounds are outside scope. |
| [Agent16F2FixedBase4AllBase.md](../nondecimal/rooted-exterior-schedules/overflow-101100-reachable-scc-classification.md) | For fixed `101100`, all rotations and all bases, a reachable spatial SCC exists exactly in base four. | Mathematical all-base reachable periodic exterior iff base4 is the k=1 specialization of PaperRepeated101100Exterior, at every phase. A genuine nine-edge reaching path and loop are checked. Computed957-state/1012-edge totals, four-SCC/depth census and unrelated numerical controls are not claimed.
| [Agent16F2ParametricRootFamily.md](../nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md) | For `g_r=1 0^r11 0^(r+1)`, all rotations: roots exist exactly at bases 4 through 6 for `r=1`, and `2^(r+1) <= b <= 2^(r+2)-3` for `r>=2`; exactly four carry assignments. | **Complete:** PaperParametricRoot proves the exact base intervals and duplicate-free exhaustive four-history count for every r, base and temporal rotation. Original CanonicalRootColumn/TStep bridges preserve every coefficient and prescribed high carry. The full binary-block converse, forced reset and all three arithmetic cases are symbolic. Separate numerical-control census and higher spatial columns are not claimed. |
| [Agent16F2Repeated101100.md](../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-root-histories.md) | For `(101100)^k`, all positive `k`, rotations and bases, roots exist exactly in bases 4, 5 and 6, with exactly `4^k` carry histories. | Complete all-base, all-positive-repetition and arbitrary cyclic-phase root classification: PaperRepeated101100. Exactly 4^k full carry histories in bases 4,5,6 and zero otherwise; six-periodic coefficients are derived, and both directions use the original canonical-root TStep column. No higher spatial column or finite numerical-control census is claimed.
| [Agent16F2RepeatedSecondNoGo.md](../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md) | For the repeated family, all positive `k`, rotations and bases, a reachable spatial SCC exists exactly in base four. | Complete all-base/all-k/all-phase reachable spatial-cycle iff base4: PaperRepeated101100Exterior. Derived actual two-column transfers, complete kernel-checked rank certificates exclude bases5/6; the literal nine-edge root-to-loop witness gives sufficiency at every repetition/rotation. Bidirectional original TStep prefix bridges preserve high carries. Full numerical graph/SCC census and unrelated controls remain separate.
| [Agent16F2TwoColumnFamily.md](../nondecimal/rooted-exterior-schedules/power-of-two-overflow-two-column-paths.md) | For every r>=1 and base2^(r+1), the stated schedule admits the four explicit distinct canonical-root two-edge paths. | **Complete:** PaperParametricTwoColumns proves all-r literal formulas and exact bounds/updates in the source position graph and original TStep prefix. Four distinct actual width-two paths retain the specified coefficients and high carries. No exhaustive two-column census or longer continuation is inferred. |

## Agent19: two finite-core claims

| Source | Paper statement being audited | Coverage and remaining obligation |
| --- | --- | --- |
| [Agent19FiniteCorePumping.md](../certificates/finite-core/finite-core-mirrored-lattice-pumping.md) | The report's finite commuting-strip checker certifies an exact ordinary step for every repetition count on its mirrored finite-core template; its cycle conditions then certify all-time nonpalindromic behavior. | **Partial.** Carry-map idempotence, repeated normalization, ordinary-step soundness and cycle iteration exist in MovingWall/MultiCounterJunction. No theorem was confirmed connecting this exact checker, either commuting-strip alternative, phase/core update and guard to those frameworks. |
| [Agent19SharpCycleBudget.md](../certificates/finite-core/finite-core-cycle-sharp-starting-gap.md) | A nonshrinking accepted cycle has the sharp phase-compatible initial gap `rho + m*max(0,ceil((2m-min(prefix)-rho)/m))`, with all-lap sufficiency and first-lap failure below it. | **Partial.** Agent205.CyclicGuards already proves the exact prefix-reserve equivalence and all-lap guard propagation. The least compatible congruence-class representative and the finite-core checker adapter remain. |

## Recommended completion order

1. **Share a faithful canonical-root/column relation across the Agent10/12/16 work.** Connect it to the existing normalization/transducer semantics once. Distinguish spatial reachability, temporal closed walks, neutral accepting cuts and ordinary center realizations in the theorem types.
2. **Reuse F1 for its actual decimal domain.** Prove the open-path/state-zero comparison needed by the factor-basis note, then certify the particular forbidden factors or run families. For the three-through-six-column Agent12 chain, retain carry-history multiplicity and prove each weighted transfer table is complete before using its count or acyclicity.
3. **Finish the K1 semantic bridges.** The expensive stored-row mismatch tables and even-overflow periodic reduction are already formalized. The remaining work is the physical displacement implication, odd-overflow reduction and steady-carry alignment, not another copy of the finite coefficient tables.
4. **Connect the finite-core checker to the existing pumping machinery.** After that adapter, reuse Agent205's reserve theorems and add the phase-rounding/minimality lemma for the sharp budget. Do not reprove monotone bit-carry idempotence or generic cycle induction.
5. **Treat the ternary and carry-rigidity families as separate certificate projects.** Each requires both a semantic reduction and complete, kernel-checked finite data. A Python enumeration or theorems about a nearby transfer format are not completion of those source claims.

This audit deliberately leaves genuine semantic obligations visible. It provides reuse targets for the next conversion work without promoting local arithmetic, finite samples or differently quantified theorems to complete coverage.
