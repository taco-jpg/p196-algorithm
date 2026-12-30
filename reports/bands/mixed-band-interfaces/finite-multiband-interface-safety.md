# REPORT_215 section5: finite interfaces, exact guards, and ordinary soundness

## Source and completed statements

The source is [REPORT_215](../../boundaries/multiband/global-residues-and-affine-run-growth-paper.md), section5. The new package imports the complete literal transition model from `PaperMultiBand`; its existing `Layer`, `Config`, `CoreTrim`, `LegalStep`, ordinary carry calculation, and original `Lychrel196.step` retain their meanings. All paired input bands have length `extra+2`, and every band label lies in0..18 except9. Finite blocks and the center may contain9.

The proof establishes the finite state bound, run-length-independent exact palindrome test, finite literal trim enumerations, exact repeated-translation guard criterion and minimal initial reserves, coordinatewise growth criterion, and conditional all-time ordinary-orbit soundness. It does not search for or assume existence of the missing concrete closed cycle.

## Exact normalized-digit palindrome test

`Partition.lean` constructs the actual left and right finite digit pieces at each interface. `core_partition` and `outer_partition` identify them inside the original normalization, including the shifted alignment and leading1 in the overflow case. Every opposite finite pair has exactly equal length.

The original `Agent109.Cert.shape_palindrome_iff` then cancels the matched constant runs and reduces whole-word reversal equality to reversal equalities of opposite finite pieces plus central symmetry. `core_palindrome_iff` performs this argument recursively through arbitrary many bands; both implications are proved.

`short` erases every extra run length while retaining all labels and finite words. Thus it sets every paired run to length2. `length_two_test` proves that this transformation preserves the actual normalized-word palindrome condition. `palindromeTest` is the decidable reversal equality of that shortened normalization. `exact_palindrome_test` connects it directly to `Lychrel196.Palindrome (Lychrel196.step n)` for a literal canonical initial pair word. Shortening is used only to evaluate the finite test; it is not claimed to preserve the integer itself or its successor.

## Explicit finite state bound

`StateBound.lean` encodes an interface shape by its r labels and r+1 finite words, including the center. It imports `PaperInterfaceDictionary.Enumeration` for the duplicate-free enumeration of all19-symbol words of length at mostH; that helper reuses the repository's existing generic finite products.

The label alphabet contains exactly18 non9 symbols. The complete encoding cover is the Cartesian product of length-r label choices and length-(r+1) bounded-word choices. `stateCover_length` proves exactly

`18^r * (sum_{j=0}^H 19^j)^(r+1)`.

`stateCover_nodup` proves duplicate-freeness. `bounded_state_in_cover` places every valid capped configuration in the cover. `encoding_injective_on_shapes` proves that equal encodings give equal shapes after erasing run lengths, so the list is an actual upper bound on the number of interface states. Canonicality and center symmetry can only select a subset. A finite cap is an input hypothesis; no universal cap is derived.

`FiniteTrims.lean` supplies complete filtered lists of exterior, interior, and center trim choices. Their membership equivalences are the literal raw word equations, with no maximality convention. The original raw-length identities prove all choices lie inside the finite enumerations. For source blocks of length at mostH, exterior trims are at mostH+1, the two interior trims sum to at mostH+2, and twice a center trim is at mostH+2. These bounds account for both overflow modes.

## Relengthing literal edges

`setLengths` assigns requested integer lengths to the same finite shape. Every conversion to a natural extra is justified by the guard at least2. `setLengths_values` proves the resulting physical band lengths are the supplied integers exactly.

`CoreTrim.relength` and `step_relength` start from original literal trimming witnesses. They retain each raw finite-word equation and prove all new run equations whenever the target length vector is the source vector plus the old signed increment. This is the bridge from a finite interface edge to its action on arbitrarily large guarded runs. The new action is derived; it is not an assumed ordinary transition.

## Exact finite guard and growth criterion

For phase increments d, `phaseLengths` is the literal vector

`x_i + k*Delta_i + p_{j,i}`.

The existing prefix-deficit reserve is used without a replacement maximum semantics. `all_guards_iff` proves that every phase in every lap stays at least2 exactly when the initial vector dominates the coordinatewise reserve and every total gain is nonnegative. The negative-gain direction imports the already proved actual negative-drift obstruction.

`indefinite_guards_iff` eliminates the initial vector, and `least_initial_vector` proves that the source formula `2-min_j p_{j,i}` is coordinatewise minimal. `phase_growth_iff` and `every_band_grows_iff` prove exact positive-drift criteria, using the quantified definition that for every height there is a time after which all later values exceed it. Zero and negative drifts are excluded by the converse.

## From a supplied finite cycle to the original ordinary orbit

`LiteralEdge` contains a valid input and output configuration and an original `Config.Step` witness. `EdgeCycle` contains a positive period, a fixed band count, these literal edge witnesses, and exact closure of the finite shapes. Arbitrary function values outside the finite period play no role. The edge gain is derived from the difference of its actual before/after band lengths.

For any initial vector satisfying the guard criterion, `segment_step` uses relengthing and shape closure to construct every transition at every lap. `segment_wrap` proves the exact transition from the final phase to the next lap's first phase. `segment_lengths` gives the stated phase/lap physical lengths; `actual_band_growth` specializes the growth criterion to those represented lengths.

`segment_numeric` inductively identifies the pair word of `Lychrel196.orbit n (k*P+j)` with this constructed configuration. It uses the existing ordinary transition identity, not an assumed orbit recurrence. `ordinary_safe` combines this bridge with the finite exact palindrome tests. The public `finite_guard_soundness` substitutes the least initial reserve: a supplied shape-closed literal cycle, nonnegative coordinate totals, failing phase tests, and a canonical initial realization yield an ordinary orbit that avoids palindromes forever starting after its first step, exactly as the source states.

The initial realization remains explicit. The theorem neither claims the initial integer itself is nonpalindromic nor supplies a concrete cycle. It proves safety of the orbit beginning at its actual first successor.

## Files and verification

| Module | Source obligation |
|---|---|
| `Partition` | Actual matched finite-digit partition, both overflow modes |
| `Palindrome` | Exact finite test and all-length invariance |
| `Relength` | Literal edge applicability at all guarded lengths |
| `Guards` | Complete all-lap criterion, least reserves, and growth iff |
| `Cycles` | Actual phase/lap lengths, ordinary iterations, conditional infinite safety |
| `StateBound` | Duplicate-free finite cover, exact count, shape injectivity |
| `FiniteTrims` | Complete literal trim enumerations and finite bounds |
| `Main` | All33 registered endpoint axiom reports |

All eight modules compile under Lean4.19.0 and Std. Independent semantic review checked all seven proof modules against source section5, including the guard scope, actual edge/carry bridge, wraparound, and first-step convention. No custom axiom, admitted proof, native evaluation, finite-period cutoff, or assumed future ordinary dynamics is used. Official repository verification and independent kernel replay apply during integration together with the imported dictionary helper.
