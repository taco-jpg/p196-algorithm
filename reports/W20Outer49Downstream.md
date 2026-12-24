# Actual outer third coefficient2 excluded at phase49

Status: PENDING CANONICAL VERIFICATION.

## Exact statement

The single registered endpoint
`W20ScalarT240.PrefixWindow45.Outer49Downstream.caps_phase49_third_ne_two`
has the original premise `capsB width rows = true` 和 an offset
`b = 0 ∨ b = 80 ∨ b = 160`. It concludes

`(rows.getD (b+49) []).getD 2 0 ≠ 2`.

Thus the actual outer third coefficient is excluded at rows49,129,209.
There is no copied-domain, native SAT assignment, extra carry, or row-period
premise. The required width follows from the existing cap width theorem.

## Reused physical result 和 projection

The accepted physical endpoint
`OuterThird49.caps_phase49_prefix_ne_10_6_2` excludes the complete prefix
`[10,6,2]` at indices `49+80*k.val`, for `k : Fin 3` 和 width at least3.
Its eight-edge proof remains unchanged. The [accepted dependency receipt](https://github.com/taco-jpg/p196-algorithm/blob/cc760e060228f5e24a70ed529f7098fd2b67f00a/reports/research/W20ScalarT240OuterThird49/verification.json)
binds source `aaab426de4f383290b624764ef166af89de76c98`, two selected
builds, two fresh official replays, two audited endpoints, 和 no errors.

The existing actual-cap Forward theorem places the same row's first three
coefficients in `forwardDomain 49`. Among its13 already published tuples,
the only tuple whose third coefficient is2 is `[10,6,2]`. The new module
checks this single finite implication directly over the imported list.

Assuming an actual third coefficient2 therefore fixes that same row's
three-coefficient prefix to the excluded tuple. Three explicit Fin3 cases
map offsets0/80/160 to indices0/1/2. These cases preserve the actual row
equations; no unknown rows or carries are identified between laps.

## Scope 和 limits

This group contains **1 module / 1 public endpoint** at
`lean/P196/W20ScalarT240/Outer49Downstream.lean`. Its only new finite check
visits the existing13 Forward49 tuples. It constructs no new source domain,
transition table, search, propagation result, or physical obstruction.

The earlier four-edge retained-prefix witness beginning `[10,6,2]`
remains a valid witness in its weaker relation. The additional accepted
physical continuation now excludes that prefix for actual full caps;
there is no conflict between the statements.

The result is a necessary constraint on the W20 construction. It provides
no accepted cap witness, full search exclusion, or decision of P196.
