# REPORT_205 D3: isolated interfaces and ordinary finite-word isolation

## Source theorem and representation

This package converts `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, Theorem D3, including its complete translation/reflection law, arbitrary-itinerary consequence, reflected-return velocity, exact one-step core support bounds, and the stated sufficient initial separation `2m+3` for finite ordinary words. The subsequent D4–D7 consequences are not claimed here.

A `Profile` contains an actual coefficient function `Int → Nat`, a bound of18 everywhere, an interval `[lo,hi)`, and constant symbols on the two complementary tails. Both tail symbols differ from9. The interval may be empty. The tail symbols may coincide; distinctness is not required for D3. Any source profile with the stated eventual tails supplies this data by choosing tail cutoffs.

## Carries are constructed and unique

`scan` calls the established `Agent109.norm` on a finite list of actual input coefficients. `fromLeft` begins with the stable tail carry and scans from the chosen left cutoff. Its bit bound and recurrence are proved, giving `left_exists`; reflection supplies `right_exists`.

`left_unique` and `right_unique` prove uniqueness among all globally bit-valued fields satisfying the actual quotient recurrence. A non9 tail column resets any entering bit. Agreement then propagates through the finite distance to an arbitrary target coordinate. Thus the selected fields do not depend on a freely chosen itinerary, guessed boundary bit, or particular cutoff. Classical choice selects an already constructed unique field.

The scalar maps `f`, `g`, and `tOf` are reused from the preceding run-rewrite package and the existing normalizer. No normalization algorithm is duplicated.

## Exact update and covariance

For a Boolean mode `d`, `offset d` is0 or1. The update is the source formula in uniform notation:

`u'_i = g(u_i,left_i) + g(u_(i-offset d),right_(i-offset d))`.

Every emitted digit is at most9, so the output remains bounded by18. Direct non9 resets prove the exact support bounds:

| Mode | Guaranteed updated core interval | New tail symbol |
|---|---|---|
| No overflow | `[a-1,b+1)` | `2*tOf s` |
| Overflow | `[a,b+1)` | `2*tOf s` |

New tail symbols are even and cannot equal9. These facts construct the updated `Profile`, making arbitrary finite itineraries well-defined without a closure assumption.

Translation of an actual field satisfies the translated quotient recurrence. Reflection exchanges the directional recurrences. Uniqueness identifies these with the transformed input's fields. `update_translation` and `update_reflection` prove the exact identities, including the overflow shift and its sign.

`run` composes updates chronologically, and `overflows` sums their offsets. `run_translation` and `run_reflection` prove the arbitrary-itinerary identities. `reflected_return_velocity` assumes the source's literal translated return and derives reflected velocity `O-v`. The evolved cutoff identities are exactly `lo-m+O` and `hi+m`.

## Actual finite-word and ordinary bridges

`extend` zero-extends a literal units-first list to integer coordinates. `finiteProfile` supplies its two nonneutral zero tails.

`finiteLeft` uses the established normalizer's carry on the actual prefix. It includes the final carry at the original width and resets to zero beyond it. Its full quotient recurrence is proved; uniqueness identifies it with the two-sided field. `finite_emission` identifies the complete emitted-digit field with the zero extension of `normalize W 0`, including its possible new leading digit.

Input symmetry identifies the right field with the reflected actual left field. `actual_finite_step` proves that the two-sided update equals the zero extension of `Agent109.stepWord W` at every integer coordinate. Its mode is tied to the normalizer's actual final carry. This includes index0, the original highest position, and the overflow endpoint.

`ordinaryProfile n` uses the actual canonical pair word. `clock n` is computed from its real quotient carry. Original-name compatibility proves `ordinary_step`. The complete `itinerary n m` follows original `Lychrel196.step`, and `ordinary_run` identifies its two-sided result with the actual ordinary pair word after `m` additions. `ordinary_overflows_width` identifies the overflow count with actual canonical width increase. There is no supplied clock or assumed orbit correspondence.

## Quantitative isolation

Two profiles agreeing on `[a,b)` with non9 reset coefficients at both endpoints have equal directional carries on the relevant interior. `one_step_agreement` proves their next rows agree on `[a+1,b-1)` in either mode.

Suppose an isolated profile has core `[lo,hi)` and initially agrees with the actual finite word on `[a,b)`, with

`a+2m+3 <= lo` and `hi+2m+3 <= b`.

`isolated_itinerary` derives agreement on `[a+m,b-m)` after the complete itinerary. The exact core bounds leave at least three reset symbols between this retained window's boundary and the evolved core on each side. No future agreement is assumed. The same theorem applies to every shorter itinerary prefix because the original margins satisfy every shorter bound.

These windows need not partition the finite word. For one interface, choose `a` at the end of the preceding core or outside cap and `b` at the start of the next core or outside cap. Its window uses the entirety of the two adjacent constant gaps. Neighboring interface windows overlap in their common constant bulk. Thus a gap of `2m+3` between neighboring cores supplies exactly the stated margin for each interface; no doubled gap is required.

`ordinary_isolation` applies the result to the actual integer orbit and its computed itinerary. `ordinary_isolation_inside` also assumes `0<=a` and `b<=initial width`, then proves each retained coordinate is a genuine canonical output position and has the modeled coefficient. Width monotonicity follows from the proved nonnegative overflow count.

## Files, validation, and limits

| Module | Responsibility |
|---|---|
| `Fields` | Constructed carry fields, recurrences, reset laws, uniqueness |
| `Update` | Actual update, tail closure, support bounds, covariance |
| `Itinerary` | Complete composition, overflow shift, return velocities |
| `Isolation` | Reset-ended agreement and derived `2m+3` separation |
| `FiniteLists` | Zero-extended list algebra and actual prefix carries |
| `FiniteStep` | Complete finite normalize/refold correspondence |
| `Ordinary` | Original orbit, computed itinerary, width and isolation |

The root is `P196.Bands.Interfaces.IsolatedInterfaces.Ordinary`: seven modules and27 fully qualified endpoints. Axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. Official repository verification and lean4checker replay are handled by the parent integration process. Independent semantic review of the complete package passed.

The theorem retains the source's initial literal profile agreement and explicit separation, or its given profile-return premise where a velocity is concluded. It does not assert that such returns exist, derive boundedness of every actual interface, certify a compatible finite growing template, prove D4–D7, or prove decimal Lychrel existence.
