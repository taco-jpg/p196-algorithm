# Actual [16,9,9]: five predecessor rows

Status: source-only Lean draft; native verification and genuine independent review remain pending. P196 remains undecided.

## Exact assertion

For k >= 5 and W >= 5, take a supplied canonical digit row d for orbit 196 k with its first three symmetric column sums equal to [16,9,9]. The public endpoint `actual196_sixteen_nine_nine_five_predecessor_profile` proves W >= 7 and supplies five actual canonical predecessor rows. It retains both b=0 and b=1, with b and the final reflected bit h bounded by 1.

| Row | Time | Width | Mode | First three sums | Low carries | Reflected carries |
|---|---|---|---|---|---|---|
| r | k-1 | W | NG | [8,4,9+5b] | [0,0,0,b] | [0,0,1,1] |
| s | k-2 | W | NG | [4,2,4+3b] | [0,0,0,0] | [0,0,0,1-b] |
| t | k-3 | W | NG | [2,1,2+b] | [0,0,0,0] | [0,0,0,b] |
| v | k-4 | W | NG | [1,0,11] | [0,0,0,1] | [0,0,1,b] |
| z | k-5 | W-1 | G | [10,9,1] | [0,1,1,0] | [1,0,0,h] |

Each row has eight fields: canonicality at the stated actual time, admissibility, terminal carry/mode, nextWidth, the complete indexed next-column equality, prefix, low carries and reflected carries. Thus the public assertion contains 40 linked history fields, with each equality targeting the same next row used elsewhere in the chain.

## Scalar mechanism and case exclusions

The first output column 16 rules out growth because an outer growing output is at most 10. The first two nongrowing cells give input sums 8 and 4 and reflected carries 0 and 1. The third cell is exactly `NgCell x 0 1 9 l h`; the reused lemma forces x=9+5l and h=1. The bit l is b. Both input sums 9 and 14 are retained.

For the next row, the growing alternative with first output 8 has old outer sum 17. Its second output is at least 7, contradicting the required 4. Nongrowth gives first two sums 4 and 2. The new third-cell statement is

`NgCell x 0 0 (9+5*b) a h -> x=4+3*b and a=0 and h=1-b`, for b<=1.

For the third row, the growing alternative with first output 4 has old outer sum 13; its second output is at least 3, contradicting 2. Nongrowth gives sums 2 and 1. The other new third-cell statement is

`NgCell x 0 0 (4+3*b) a h -> x=2+b and a=0 and h=b`, for b<=1.

Both new scalar lemmas split only b=0/b=1 and use omega on the exact NgCell equations. Their diagnostic enumeration was performed once: 152 bounded assignments and two satisfying antecedents per lemma; all four antecedents satisfy the claimed conclusion. These finite checks are diagnostic evidence, not native Lean acceptance.

The fourth and fifth private incoming profiles are reused literally from the accepted corrected small-u provider. The fourth excludes growth: first/second outputs 2 and 1 would force the delayed third output to be at least 9, while the actual third output is 2+b<=3. Nongrowth gives [1,0,11] with the displayed cuts. The fifth profile then forces growth with [10,9,1].

## Actual rows and widths

The construction invokes the accepted private actual-predecessor argument five times. Its canonicality and full column joins are instantiated on the successive actual rows. The first four nongrowing widths are substituted using the corrected orientations W=L, W=N, W=P and W=Q with each existing width equality reversed; W remains in scope. The last growing width satisfies R+1=W.

R>=4 follows from the predecessor construction. If R=4, symmetry identifies the second and third sums, contradicting 9 and 1. If R=5, the middle column sum is even, contradicting 1. Therefore R>=6 and W>=7.

## Reuse, provenance and limits

Nineteen low-level private declarations are literal bytes of the corrected native-accepted SmallSixteen source b2a263211b7d0a933f9f6413f717ea5d516fd5b1. Its exact source acceptance is recorded by original native run 51988287411 and saved receipt 7ce6e2e17793f15f1c777912b0c4e311064ef086. These private facts are reused; no additional mathematical credit is claimed for them. The scalar ng_zero_one_nine is reused literally from FourteenThirteenNine source24a1d1cc292ebe2ea4b0e3eea735da08576eb63c, which is source/API reviewed and native pending. The new file imports only Foundations.LychrelDigitSums; native compilation will verify all new local uses in this module.

Three complete before/after adaptation frames are saved. They document the two affine incoming-profile adaptations and the five-row actual construction. The accepted public small-u theorem is not copied as a separately claimed theorem or called with an invalid u=9 premise. This public result explicitly starts at W>=5 and does not reuse the old u<=7 argument excluding W=4.

R134 reviewed the proposed carry formulas symbolically before the draft; that assistance is not a genuine source review or native acceptance. Incoming is assigned the separate source/API review. The fixed next3/full4 native cohort is not enlarged by this file.

The new result addresses the u=9 arm produced by the proposed SevenSixNine incoming profile and returns it to the already studied [10,9,1] family. It establishes neither occurrence of that arm nor Entry, First228, physical realization, or resolution of P196.
