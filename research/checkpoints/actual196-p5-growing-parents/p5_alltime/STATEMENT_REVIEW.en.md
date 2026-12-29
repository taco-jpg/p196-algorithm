# Independent statement review: literal196 at every age

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/eroding_run`. This role attribution binds the source below; it is not a cryptographic signature.

**Verdict: accepted.** The early-age width/parity proof and the all-age composition preserve the supplied canonical row and cover every natural-number age. No specification problem was found. Reviewer executions of Lean, providers, checkers, numeric orbits, and finite-prefix replays: zero.

Reviewed source: `P5AllTime196Exclusion.lean`, 1971 bytes, SHA256 `279f5da5c63a7086a474b68ff164265ba49df332ece6c2bf51a50c33d46045f9`, Git blob `50e9f5f660ad0e0ccf1cc80f8f797c2666f2e36b`.

Namespace: `P196.Direct196Nongrowth.P5AllTime196Exclusion`. Reviewed endpoints: `early196_no_prefix_five_four_fifteen` and `decimal196_all_time_no_p5`.

## Early ages0–4

The early theorem quantifies over the supplied `t,p,L`, assumes `t≤4` and `Canonical (orbit 196 t) p L`, and excludes `Prefix (columnSum p L) L 5 4 15`.

It reuses `DecimalWidthGrowth.numeric196_width_bounds t`. Canonical width uniqueness identifies that theorem's widthW with the supplied L, so its accepted upper bound becomes `2*L≤t+7`. Together with `t≤4`, this gives `L≤5`.

The target prefix, actual admissibility, and the already accepted symmetry-width theorem imply `L≥5`. At the resulting exact width5, index2 is the central column. Its required coefficient15 contradicts the even-center clause of the same actual admissible row. No decimal step, early orbit integer, or finite folded chain is recomputed.

The auxiliary witness from the existing width theorem is used only to identify the width; the prefix contradiction remains on the original supplied `columnSum p L`. All early ages, including0 and 4, satisfy the explicit age range.

## All-age literal196 exclusion

The all-age endpoint retains the supplied `t,p,L,z`, `Canonical (orbit 196 t) p L`, `5≤L`, and `z=13 ∨ z=14`. Its exact conclusion excludes the five-column conjunction `[5,4,15,9,z]`.

The case `5≤t` directly reuses the accepted `P5AfterFiveExclusion.decimal196_after_five_no_p5` endpoint with identical arguments. The complementary natural-number case gives `t≤4`; the assumed five-column conjunction supplies the exact first-three prefix rejected by the new early theorem. Thus there is no missing boundary age or saturating-subtraction step in this composition.

This endpoint states the two five-column target exclusions at every age of the literal196 orbit. Its early helper is broader in the tail, but this module does not itself claim the broader first-three exclusion at all ages. Neither endpoint decides decimal P196 or establishes a whole-branch closure beyond its exact target conjunction.

## Existing verification evidence

All observed author receipts bind the reviewed source hash:

| Stage | Receipt | Exit | Elapsed seconds |
| --- | --- | ---: | ---: |
| Compile | `logs/compile_v1.result.json` | 0 | 1.4498208820004947 |
| Same-object kernel replay | `logs/replay_v1.result.json` | 0 | 2.259931186999893 |
| Imported expanded audit | `logs/audit_v1.result.json` | 0 | 0.9757716669992078 |

The object SHA256 is `5d88e1d6eb85137594675a9ec4714adc969083e334275975d41daeea653cff4e`. Replay and audit record equal object identities before/after; provider identities remain unchanged. These are the author's existing executions, read without repetition by the reviewer.
