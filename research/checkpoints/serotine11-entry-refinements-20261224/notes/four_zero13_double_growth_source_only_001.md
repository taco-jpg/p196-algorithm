# Conditional zero13 double growth — source-only argument

Status: complete Lean proof source prepared; compilation, official kernel replay, imported endpoint audit remain pending. The source is outside frozen native003. The actual theorem is conditional on the two supplied coefficients being zero.

## Same actual words

Fix `t ≥ 110` 和 `NongrowthRun t L 4 d e`. The selected `e,L` is the canonical source at `orbit 196 (t-4+1)`, hence clock `t-3`. The supplied `g,W` is canonical at clock `t-4`, with terminal carry one. Impose `columnSum e L 1 = 0` 和 `columnSum e L 3 = 0`: zero-based indices1 和3, the second 和 fourth coefficients of the same `e,L`.

Accepted `FourEntryPrefix.actual196_four_run_zero_gap` forces the supplied incoming `g,W` prefix to be `[10,9,0,0]` 和 the selected third coefficient of `e,L` to be10. Accepted `FourEntryPrevious.actual196_four_run_previous_source` supplies an actual canonical `h,U` at clock `t-5`, with its complete emitted word equal to the supplied `g,W`. The accepted numeric width bound plus canonical uniqueness gives `U ≥ 4`; the update width equation gives `W ≥ 4`.

## Nongrowth predecessor contradiction

Write `q = columnSum h U` 和 `c(i) = carry q i`. Suppose its terminal carry is zero. Accepted `nongrowth_to_outer_ten_source` gives `q(0)=5`, `c(U-1)=0`, 和 `q(1) ∈ {0,1,4,5}`. Thus `c(1)=c(2)=0`. The accepted exact nongrowth equation at index1 becomes

`9 = 2*q(1) + c(U-2)`.

The recursively computed carry is at most one, so `q(1)=4` 和 `c(U-2)=1`.

The two zero emitted coefficients at indices2 和3 give simultaneous forward/reflected zero output digits. Accepted `DecimalZeroGap.adjacent_zero_columns` forces `q(2)=q(3)` with `q(2) ∈ {0,9}`. The ordinary column equation at index2, with `c(2)=0`, excludes `q(2)=9`. Hence `q(2)=0`. Accepted `zero_column_carries` then forces the reflected carry `c(U-2)=0`, contradicting the value one above. The entire nongrowth predecessor alternative is removed.

## Forced overflowing predecessor prefix

For terminal carry one, accepted `growth_to_outer_ten_source` gives `q(0)=9`, `c(U-1)=1`, 和 `q(1) ∈ {9,10,11,12}`. Then `c(1)=0`. The exact overflow output formula at index1 reduces to `9 = q(1) % 10`, forcing `q(1)=9` 和 `c(2)=0`.

Apply the accepted overflow zero-birth classification at index2. With preceding coefficient9 和 incoming carry zero, only the `9,10` alternative survives, so `q(2)=10`. Apply the same classification at index3: its preceding coefficient10 forces `q(3)=9`. All occurrences use the same recursively computed carry function, with no separately chosen carry bits.

## Actual conclusion 和 scope

The returned `h,U` is the actual canonical word at clock `t-5`. Its terminal carry is one, its prefix is `[9,9,10,9]`, 和 `U+1=W`. The supplied next source still has terminal carry one, with `W+1=L`. Both complete emitted-column equalities are retained:

- `nextColumns (columnSum h U) U i = columnSum g W i` for every `i<W`;
- `nextColumns (columnSum g W) W i = columnSum e L i` for every `i<L`.

Thus the conditional actual history has two consecutive growth additions immediately before the selected four nongrowth additions. The result removes one actual predecessor carry alternative while retaining the identical `e,L`, `g,W`, 和 actual `h,U` witnesses. It does not assert occurrence of the zero pair, exclude the whole four-nongrowth alternative, or resolve P196. No first-hit hypothesis is required for this stronger conditional source theorem; it applies directly to any selected first-hit run satisfying its premises.

## Lean endpoints

- `Direct196Nongrowth.FourZero13DoubleGrowth.nongrowth_ten_nine_zero_zero_impossible`
- `Direct196Nongrowth.FourZero13DoubleGrowth.overflow_ten_nine_zero_zero_source`
- `Direct196Nongrowth.FourZero13DoubleGrowth.actual196_four_run_zero13_double_growth`

Only accepted `FourEntryPrevious` 和 `FourEntryPrefix` are direct imports. The separate source-only record binds their accepted source/object bytes, the reused API modules, the complete imported project closure from frozen native003, 和 the original acceptance records. There is no new dependency reconstruction or native execution in this preparation.
