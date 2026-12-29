# Agent16 exact interval preimages: Lean coverage

Source: [Agent16F2ExactIntervalPreimage.md](automata/exterior-position/integer-interval-backward-feasibility.md), the complete mathematical preimage and backward-feasibility theorem. The source executable is `calculation/decimal_frontier/lattice_formats/code/agent16_interval_preimage.py` in the committed repository tree.

## Exact public scope

`P196.PaperIntervalPreimage.exact_interval_algorithm` applies to every integer base `b>=2`, every finite temporal length `p`, and any time-indexed frame containing the binary overflow, low/high carry bits and a legal partner digit at overflow times. It proves, simultaneously for every `t<=p`, that the computed suffix domain consists of valid, ordered, mutually separated closed integer intervals and represents exactly the starting coefficients of full trajectories through the remaining `p-t` transitions. Each witness supplies every integer coefficient and every Boolean carry, including the final legal coefficient.

The theorem permits `p=0` as the immediate terminal case, so it includes every positive period required by the source. At nonoverflow times the partner field is unrestricted and unused; the source bridge stores the omitted partner digit as zero using the existing exact quotient. No temporal equation equating the terminal and initial coefficient is included in relaxed feasibility.

`source_algorithm_complete` gives the complete membership and emptiness equivalence for the existing all-base natural-number `PaperRepeated101100Exterior.LocalStep`. Its premises are only `b>=2` and validity of the supplied cut at each of the finitely many times. `empty_excludes_actual_path` and `empty_excludes_positionEdge` give the original transducer and graph consequences.

## Six exact affine pieces

`Affine.lean` defines the literal normalized transition

`(x+L) % b + (Y if g else (x+c) % b)`

with the exact demanded carry `(x+c)/b=H` and legal coefficient interval `[0,2b-2]`. Boolean carries are interpreted as the integers zero and one.

`regions_cover` and `region_unique` prove the exhaustive, disjoint partition into `[0,b-2]`, `{b-1}`, and `[b,2b-2]`. `transition_affine` proves each of the source's six printed intercepts, with slope one at overflow times and two otherwise, from the actual modular digit values. `demanded_carry_interval` proves the equivalent interval `[bH-c,b(H+1)-1-c]`.

`affine_inverse_interval` proves the integer equivalence for every positive slope, using the lower endpoint `-((k-a)/m)` and upper endpoint `(z-k)/m`. These are precisely the source's ceiling and floor, including negative values. `preimagePiece` intersects these bounds with the regime and demanded-carry interval. `preimage_exact` proves both directions against the actual transition. It needs no finite enumeration of coefficients, experimental control or assumed affine recurrence.

## Exact integer unions

`Intervals.lean` implements insertion and normalization of finite interval lists. Empty intervals are removed. Insertion sorts by location, combines overlapping or adjacent intervals, and keeps separated pieces distinct.

`contains_normalize` preserves exactly the integer union. `normalize_valid` excludes empty stored components. `normalize_separated` proves that every earlier component ends at least one missing integer before every later component begins. `normalize_empty_iff` connects literal empty output to absence of any represented integer. Thus an interval hull is used only after overlap or integer adjacency is proved; the algorithm never fills a genuine integer hole.

## Every temporal suffix

`terminal_domain` initializes `D_p=[0,2b-2]`. `suffix_recurrence` is exactly `D_t=Preimage(F_t,D_(t+1))`. `suffix_domain_exact` proves the full backward induction.

`Trajectory` contains all coefficient bounds and all actual modular transitions. `feasible_iff_trajectory` constructs and recovers complete functions of temporal coefficients and binary carries, so the suffix theorem is not merely an abstract reachability recurrence. `full_domain_empty_iff` proves both directions between an empty full domain and absence of any relaxed full trajectory. `empty_excludes_closed` supplies the immediate implication for time-closed trajectories.

## Existing source and original transducer

`transition_local_iff` proves exact equivalence between the integer transition and the frozen all-base natural-number `LocalStep`; casts preserve division, remainders, binary carries and both coefficient bounds. `trajectory_to_nat` uses the proved nonnegative coefficient bounds to recover the source trajectory, so `full_domain_local_iff` and `full_domain_local_empty_iff` are complete in both directions.

`actual_step_local` invokes the existing proved `source_step_of_tstep` quotient. It reads the binary carry from the actual outgoing high port. `actual_path_start_mem` places the starting coefficient of every original `MultiCounterJunction.TStep` path into the computed domain. This retains the actual input/output state data and uses only the coefficient bounds and valid supplied cut required by the source. It does not require endpoint closure.

`positionColumn_start_mem` consumes a complete existing `PositionColumn`, including its actual steps, valid ports and closed coefficient history. `empty_excludes_positionEdge` therefore excludes every outgoing source graph edge when the relaxed domain is empty. The argument does not replace the graph semantics by the affine formulas.

## Excluded claims and verification

The source's random tests, diagonal finite demonstrations, six boundary-parent catalogues, 32-successor counts, at-most-three observed interval components and positive-control SCC census are computed observations and are not proof inputs or newly formalized claims. No uniform bound on the number of interval components or algorithmic running time is asserted. Nonempty relaxed domains do not imply temporal closure, a source edge or an SCC. No arbitrary-parameter diagonal acyclicity, center realization, ordinary integer orbit, Lychrel number or 196 outcome is claimed.

All six modules compile with Lean 4.19.0 and Std. Main lists all 26 registered endpoints for axiom inspection; each new module is independently replayed with `lean4checker`. No admitted proof, native evaluation proof, new axiom or finite parameter cap is used. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.
