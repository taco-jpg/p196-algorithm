# Phase51 second coefficient 和 actual low carry

Status: PENDING. Source is complete; canonical compilation, official kernel replay 和 endpoint axiom audit remain pending.

This group contains **1 module / 2 public endpoints** in
`lean/P196/W20ScalarT240/OuterSecond51.lean`.

| Public endpoint under W20ScalarT240.OuterSecond51 | Exact scope |
| --- | --- |
| `second_carry_of_forward51` | For Q in the existing Forward51 domain, Q[2] != 9, 和 inlet <= 1, Q[1] = 4 + 4 * (norm Q inlet).2. |
| `caps_phase51_second_lowCarry` | For the original capsB predicate 和 b in {0,80,160}, actual row[b+51][1] = 4 + 4 * actual lowCarry(b+51,row[b+51],3). |

## Argument 和 reuse

The already accepted Forward51 list has 17 three-coefficient prefixes.
The separately accepted `OuterThird51.caps_outer_third_ne_nine` removes
the two prefixes whose third coefficient is 9. The source filters that
existing list; it does not copy or regenerate a prefix table.

For the remaining 15 prefixes, the second coefficient is 4 with third
coefficient 3..8, or it is 8 with third coefficient 10..18. A binary low
inlet produces no carry through the first coefficient 6 or the second
coefficient 4/8. The carry after the third coefficient is consequently 0
or 1 in exactly the required branch. The small Lean decision checks these
30 existing prefix/inlet combinations.

The actual-cap consumer uses `caps_offset_forward_profile` and derives its
width condition from `caps_width_four`. It instantiates the existing
outer51 theorem separately at Fin3 values 0,1,2. The actual low inlet remains
`leftLow (b+51) (cut (b+51))`; only its established binary bound is used.
Existing take/getD lemmas transfer the same row's second 和 third values.

The resulting equality retains the correlation between the second coefficient
和 the actual low carry after three coefficients. It imposes no frozen domain,
chosen inward carry, or identification of rows across laps.

## Accepted dependencies 和 limits

Forward51 和 WidthFour are bound to accepted profile source
`e3daa7fa3883510d57441a65b93c2f9e4057f73a`, with receipt retained at
`9d3abb0ab89f5ca88b57d07e4562769aa259aaaf` under
`reports/research/W20PrefixWindow45/verification.json`.
The outer51 consumer is accepted source
`721f187bbdb3cd23337a328bdb2890904f0b407d`, published at
`dd106cd8c8873e38494b5f844541bc37a31ba803`.
The dependency manifest records exact source hashes 和 accepted keys.

This is a necessary actual-cap relation. It supplies no full cap, ordinary
Lychrel witness, or P196 resolution. No serializer, native clause, constructor,
propagation control, or new prefix census accompanies this module.
