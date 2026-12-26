# REPORT_205 D7: complement-reflection and zero inner growth

## Source and exact scope

This package converts Theorem D7 in `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, including the carry/digit complement identity, both update modes, every finite itinerary, the distinct-tail translation argument, the odd-overflow obstruction, the sharp-interface special case, and the paired-template consequence for actual ordinary returns. It reuses the constructed unique carry fields, finite-word bridge, computed ordinary itinerary, and isolation theorem from `PaperIsolatedInterfaces`.

All two-sided rows take values in `{0,...,18}` and have eventual non9 constant tails. The core interval can be empty. The distinct-tail hypothesis used for translation rigidity is explicit; the complementary specialization derives it from `c != 9`.

## Canonical cuts and translation rigidity

`IsCut u A c` means that `u c != A` and every earlier coordinate equals `A`. A bounded core with distinct eventual tails has such a cut: a nonnegative least-witness argument searches from the left cutoff and uses the right tail as a witness. `canonicalCut` selects this unique coordinate.

`canonicalCut_shift` proves that translating a profile by `v` moves its cut by exactly `v`. Consequently, two translates of a distinct-tail profile are equal only when their translation parameters agree. This also proves that the profile has no nonzero spatial translation period. No freely chosen boundary marker or reallocation of constant symbols is used.

## Complement is an actual carry symmetry

For every coefficient `s <= 18` and carry bit `a <= 1`, `complement_carry_digit` proves the two source identities by integer division:

`f (18-s) (1-a) = 1-f s a`, and `g (18-s) (1-a) = 9-g s a`.

`complemented` constructs the complementary profile, including bounded coefficients, non9 tails, and tail support. Complementing each actual carry field satisfies the complementary input's directional recurrence. The existing uniqueness theorems identify those fields with its selected carries. Thus `update_complement` proves commutation with the real update in either mode, rather than assuming complemented carries or guessed boundary bits.

`run_complement` extends this identity to every finite itinerary. Combining it with the proved reflection law gives `run_complement_reflection`: `U C R = S_O C R U`, where `O` is the sum of actual overflow offsets.

## Exact velocity, parity, and sharp interfaces

Assume the source's profile-return and complement-reflection hypotheses:

`C R u = S_k u`, and `U u = S_v u`.

The two expressions for `U C R u` are `S_(k+v) u` and `S_(O-v+k) u`. Translation rigidity equates their shifts and yields `2*v = O`. `complementary_velocity` supplies the distinct-tail condition for complementary bands. `odd_overflows_exclude_return` excludes a return when `O % 2 = 1`.

`sharp c` is the literal profile equal to `c` on negative indices and `18-c` on nonnegative indices. `sharp_complement_reflection` proves `C R u = S_1 u` at every integer coordinate, including the two positions around the cut. `sharp_return_velocity` then proves the same exact velocity restriction. These are necessary conditions for a return; existence of a sharp return is not asserted.

## Actual paired-template return

The finite source template is the existing `Agent109.template`:

`P ++ c^G ++ A ++ (18-c)^H ++ Z ++ (18-c)^H ++ reverse A ++ c^G ++ reverse P`.

`interfaceProfile c A` constructs its left isolated interface with literal core `A`, left cutoff0, right cutoff `A.length`, and the complementary tails. `paired_template_window` identifies this profile, shifted by the actual physical anchor `P.length + G`, with the complete adjacent-run window of the literal template. The proof expands actual list indices and includes empty bounded cores.

The return hypotheses are equalities with `Agent109.pairWord n` and `Agent109.pairWord (Lychrel196.orbit n m)`. The itinerary is computed from the original integer steps. `paired_width_identity` uses actual canonical width gain to derive

`2*(G'-G) + 2*(H'-H) = O`.

There are two explicit finite-isolation interfaces for the remaining bridge.

### Quantitative initial separation

`paired_isolated_return` assumes initial `G,H >= 2*m+3`, together with `m < G'` and `G' + m < G + H`. The latter inequalities put the returned interface core strictly inside the reset window retained from the initial profile. They are concrete geometric noncollision hypotheses, not assumed drift or velocity equations.

The D3 isolation theorem derives actual matching throughout the itinerary. Actual width monotonicity shows that the returned right band covers the retained window. Two complete profile cores contained in this common window must have equal global rows: the common window determines both cores and samples both constant tails. Unshifting then derives `U u = S_(G'-G) u` from the ordinary return itself.

`paired_zero_inner_growth` combines this derived return with complement-reflection symmetry and the width identity. Its conclusion is `H'=H`, `G<=G'`, `2*(G'-G)=O`, and `G'-G=O/2`.

### Phase-by-phase isolated finite neighborhoods

`IsolatedTransition n u v a b` expresses literal input agreement with the actual ordinary pair word on `[a,b)`, literal output agreement with the next actual pair word on `[a+1,b-1)`, and strict containment of both the updated source core and the target core in that latter window. It does not assume that the profile updates to the target. Its geometric margins imply the required non9 resets. `transition_row` derives the full global equality using the actual one-step agreement theorem, the ordinary bridge, and equality from the complete-core window.

`IsolatedTrace n m U` supplies these literal neighborhood and no-collision data at each of the `m` actual additions. `trace_run` derives the global profile itinerary by induction. `trace_return` then derives the return displacement from the initial and final translated core shapes.

`trace_paired_zero_inner_growth` applies that result to the physical anchors `P.length+G` and `P.length+G'` of the returning literal template. It concludes the same exact zero-inner-growth statement without requiring the quantitative initial-separation specialization. The explicit per-step isolation assumptions retain the source's requirement that interfaces remain separated by non9 bulk throughout the return.

## Files and verification

| Module | Content |
|---|---|
| `Cuts` | Canonical first-nonleft-tail cut, translation rigidity |
| `Complement` | Constructed complement carries and complete update covariance |
| `Velocity` | Exact doubled velocity, parity obstruction, sharp special case |
| `Layouts` | Literal paired-template windows and whole-profile identification |
| `Paired` | Quantitative actual ordinary return and zero inner growth |
| `Trace` | Per-step literal isolation, derived return, full paired consequence |

The root is `P196.Bands.Interfaces.InterfaceSymmetry.Trace`: six modules and23 fully qualified endpoints. Every module compiles with Lean4.19.0 without Mathlib. Axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; official repository verification and lean4checker replay are handled during integration.

The result preserves the profile-return, complement-reflection, and finite-isolation hypotheses. It does not assert that a return exists, that every actual interface stays bounded, that every returned literal template satisfies isolation, that all bands have positive drift, or that a decimal Lychrel number exists. D4–D6 are separate source claims.
