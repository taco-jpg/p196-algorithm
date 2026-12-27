# All-times actual196 [10,8,4] obstruction — uncompiled source

The proposed theorem excludes a supplied canonical actual196 row with first three folded pair sums [10,8,4], without a clock or width premise. It does not prove P196.

Let k be the row clock 和 W its width. The accepted numeric bounds give k+11≤4W 和 2W≤k+7. Thus W≥3. Symmetry rules out W=3 because columns0/2 would identify10 with4; W=4 would identify columns1/2, equating8 with4. Consequently W≥5 和 k≥3.

The proof selects predecessors using the accepted public previous_columns constructor. Each branch decision concerns the exact selected canonical predecessor 和 its complete successor-column equations.

1. Emitted [10,8,4]: the nongrowing first two cells give [5,4] with zero inner carries; the third cell gives2. A growing predecessor has first two pair sums[9,18], so its delayed third digit is8 or9, incompatible with emitted4.
2. Emitted [5,4,2]: the accepted FiveSmall cover retains NG[2,12] 和 G[14,9]. In the NG arm, low second carry1 和 reflected second carry0 force third input0, low third carry0 和 reflected third carry1. The input ports are low0010/reflected0101. In the G arm, reflected second carry0 makes the delayed third digit9, incompatible with emitted2.
3. Emitted [2,12,0]: the accepted TwoTenTwelve cover removes growth because its growing branches emit second10. Its nongrowing arm gives[1,6], low second carry0 和 reflected second carry0; the third emitted0 forces input0.

These three nongrowing transitions retain the SAME widthW. Their caller clocks k,k−1,k−2 are positive, justified by k≥3. The final row at k−3 is therefore an actual canonical[1,6,0] row. The accepted OuterOneGlobal positive-second inequality would require6≤0+2, a contradiction; that supplier needs no positive-time premise.

Ten existing private arithmetic/emission blocks are copied literally from the reviewed, native-pending TenEightSeventeen source. Its public endpoint is not invoked, 和 its third-column restriction does not cover4. Existing public FiveSmall, TwoTenTwelve 和 actual predecessor proofs are used directly. New work consists of third-column selection, exclusion of the remaining growing branches, 和 the all-times SAME-history composition.

Verification remains source-only. The34 author checks concern exact full type/audit agreement, literal reuse, inputs 和 structural obligations. They are not Lean compilation or kernel acceptance. No new enumeration, accepted-proof replay, original-payload acquisition or native action occurred.
