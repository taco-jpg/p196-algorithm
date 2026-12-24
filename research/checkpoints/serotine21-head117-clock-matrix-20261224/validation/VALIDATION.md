# Head117 matrix validation 和 raw-source review

**The fixed computations support exactly the proposed necessary matrix. No concrete mathematical or physical-index gap was found in Raw.lean.txt. Native acceptance remains pending.**

Reviewed raw source: `adbda4902bac6f5b8ff0f157aec87a035876f3be40b3c7e2f086ea7266865d4b`, 8396 bytes. Its prefix exactly preserves interface `9ccc491e135d80d08ba44df4664cd33077037256a515b2f932535a1fd5b88350`.

## Bounded validation

[validate_fixed_matrix.py](validate_fixed_matrix.py) evaluates exactly 684 folded-boundary records, all 207 admissible source rows of physical widths 1, 2, 和 3, 和 4 named ordinary integer controls. Full records are in [validation_results.json](validation_results.json), SHA256 `adc8a72a36d491d3fc2c584c1fa6296059da4b1268feb9a3e09cfea650291905`.

The boundary records use the original carry recurrence 和 folded emissions. For width at least 2, set `x=q0`, `y=q1`, `k=carry(L−2)`; retain
`a=x/10`, `b=(y+a)/10`, `h=(y+k)/10`, `c=(x+h)/10`.
Both overflow 和 nongrowth output equations are evaluated exactly. All neutral-nine values remain included: 38 records with outer9 和 36 with second9.

These boundary records are a necessary relaxation. Coincident carry indices at short widths may impose additional equalities; the enumeration does not claim every record is realizable. Initial nongrowth is explicitly supplied by the earlier head117 result. The projection gives exactly:

| S/U/R carries | S head | U head | R head | Width relation |
|---|---|---|---|---|
| 000 | (1,8) | (2,16) | (5,13) | W=A |
| 010 | (7,4) | (14,8) | (5,13) | W=A+1 |
| 010 | (7,8) | (14,17) | (5,13) | W=A+1 |

The complete physical short-width checks include 9 width1 rows, 18 width2 rows, 和 180 width3 rows. None of the width1/2 rows reach head117 after 3 steps. Exactly one width3 pair row qualifies: `[7,4,7]`; it satisfies the second matrix arm. Index1 is never read as a physical coefficient when the source width is1.

## Fixed ordinary controls

| Starting integer | Three-step ordinary history | Carries | Matrix arm |
|---|---|---|---|
| 1440 | 1440 → 1881 → 3762 → 6435 | 000 | First |
| 324 | 324 → 747 → 1494 → 6435 | 010 | Second |
| 789200 | 789200 → 792187 → 1573484 → 6417235 | 010 | Third |

All integer reverse-add histories agree with an independent evaluation of the original column carry/emission definitions.

The proposed row `[7,8,10,10,8,7]` fails as a head117 control: its ordinary realization `789100 → 791087 → 1571284 → 6393035` ends with head **(11,6)**. The fixed replacement `[7,8,11,11,8,7]`, realized by789200, ends with head **(11,7)**. Both diagnostics remain preserved. The failed proposal does not refute the necessary matrix because its final hypothesis is absent.

These are computational diagnostics only. No actual196 membership or new Lean result is claimed.

## Raw proof: physical bindings

The width helper treats widths1/2/3 through the original center parity 和 symmetry conditions. It uses no off-width second-column bound in the width1 branch. The raw proof consumes the existing initial-nongrowth endpoint once, derives B=A, then derives last nongrowth 和 C=W. Together with W≥4 和 C≤B+1, this supplies A≥3 before subsequent physical second-column accesses.

The last inverse keeps both low 和 reflected carry equations, yielding Rhead(5,13). The nongrowing middle branch yields Uhead(2,16); its two uses of the existing even inverse have the required physical-index 和 low/high zero-carry premises.

The growing middle branch retains the overflow outer equation, reflected second-column transition, 和 `folded_delay_update` at index0. Its delayed index is exactly B−1, matching overflow emission at index1. These equations yield Uhead(14,8) or(14,17). The source then obtains Ssecond4 through the existing even inverse, or Ssecond8 through the full reflected equation for odd output17.

The original functions retain equalities between coincident short-width carry indices. The conclusion keeps all actual iterPairs rows 和 widths. No coefficient, carry, or width from an independent predecessor is substituted.

Complete source findings 和 exact reused API headers are in [source_argument_review.json](source_argument_review.json).

## Verification status

This review performed bounded computations 和 source/API inspection. Lean elaboration, `omega` proof generation, official replay, 和 imported audit were not run. The initial-nongrowth dependency is source-reviewed but remains native-pending in the supplied context. Root owns the raw proof; binding owns the wrappers. There is no competing Lean proof in this validation packet.

