# SAME q6=17: correlated column7 survivor

Status: SOURCE_ONLY_UNCOMPILED. This is an additive supplied-record theorem. The complete preceding result is its first conclusion. No new row, age, room, first-return index or q8 value is introduced.

## Exact retained inlets

The old guarded 7a280 result gives A7=9. The frozen 248b earlier-six record supplies these ordinary/reflected pairs at7:

| Row | Ordinary7 | Reflected7 | Other growing input |
|---|---|---|---|
| B | 1 | 0 | Nongrowing B -> A |
| C | 0 | 0 | Nongrowing C -> B |
| E1 | 0 | 1 | Nongrowing E1 -> C |
| E2 | 1 | 0 | E2_6=9 and reflected6=0 |

System gives 8<L. The existing E2 width is J with J+1=L, so7<J. All four cells use their true physical indices, including E2 reflected6, reflected7 and reflected8. The old record is not weakened to independent scalar choices.

## The four equations

For the three nongrowing maps, including both carry recurrences:

    A7 + 10*(c_B(8)+beta_B(7)) = 2*B7 + c_B(7)+beta_B(8)
    B7 + 10*(c_C(8)+beta_C(7)) = 2*C7 + c_C(7)+beta_C(8)
    C7 + 10*(c_E1(8)+beta_E1(7)) = 2*E1_7 + c_E1(7)+beta_E1(8).

The growing equation is:

    E1_7 + 10*(c_E2(8)+beta_E2(6))
      = E2_7 + E2_6 + c_E2(7)+beta_E2(7).

Each coefficient is at most18 and every carry is at most1. The reflected cut is also the quotient of the same coefficient plus the next reflected cut; this recurrence is essential.

## Two correlated alternatives

A7=9 with B inlet1/0 forces beta_B(8)=0 and either B7=4/c_B(8)=0 or B7=9/c_B(8)=1. The successive true C and E1 cells, followed by the growing E2 cell, give:

| B7 | c_B(8) | C7 | beta_C(8) | E1_7 | E2_7 |
|---|---|---|---|---|---|
| 4 | 0 | 2 | 0 | 11 | 1 |
| 9 | 1 | 4 | 1 | 12 | 2 |

Both alternatives share:

    beta_B(8)=0, c_C(8)=0,
    c_E1(8)=1, beta_E1(8)=0,
    c_E2(8)=0, beta_E2(8)<=1.

The proof splits only on the actual B ordinary carry at8. It uses the complete four-cell conjunction, not a numeric enumeration.

In the first branch the C cell outputs4 and forces C7=2 with reflected8=0. Its E1 cell has inlet0/1 and forces E1_7=11. The E2 cell has previous coefficient9, ordinary inlet1, reflected outer6=0 and current reflected7=0; its output11 forces E2_7=1 and ordinary8=0. The second branch analogously forces C7=4, reflected8=1, E1_7=12 and E2_7=2.

No condition fixes E2 reflected8 beyond its true bit bound in this theorem. No complete-word realization, actual196 occurrence or whole-branch exclusion is claimed. The proposed two-way survivor is confirmed in the supplied-record source.

## Composition and immutable scope

New source: a3656f45d7ce8dad93e706fa0f521d31a2ee486c.
The theorem same_seventeen_outer_seven consumes exactly the complete return type of same_seventeen_outer_six, and returns that same complete record first.

The actual application already retains its SAME B/C maps and complete EightSevenOuterActualSupply. Its last physical-map field, IncomingC and SixData assemble the exact raw input on the existing e/I and f/J; no earlier supplier needs to be called again. Root owns the single unified Original9 composition and keeps the whole previous actual result first.

Public audit:2 examples/23 arguments/1 definition body. Combined audit:279 examples/2190 arguments/153 bodies, with the entire frozen277/2167/152 audit unchanged. Seven private physical-map helpers are literal copies of248b.

No host, Lean, provider, native, branch/ref or budget action occurs.
