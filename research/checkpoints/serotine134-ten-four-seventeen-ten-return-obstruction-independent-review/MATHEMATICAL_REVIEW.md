# Independent mathematical review: TenFourSeventeenTenReturnObstruction

Reviewed source: `7161255334411a5c8239d800dee1976094778c4f`, `research/checkpoints/actual196-ten-four-seventeen-ten-return-obstruction/sources/TenFourSeventeenTenReturnObstruction.lean.txt` (20,587 bytes; Git15d2ea60bc2acd7b2981c7962ffa8b85a86dfa12). The original imported audit is the sibling `ImportedAudit.lean.txt` (1,682 bytes; Gitb31a0ef60a9fd60ed4e65615647d268ede17d2eb). Both remain unchanged at author-final5ee345fc1a0d4c7da62d6327765d7ea8ed649a10.

The genuine review passes at source/API level. It inspects the complete proof, not merely the final prefix. All three physical profiles are applied to the same actual predecessor selected in each wrapper, and each proved nongrowing step preserves the original width.

## Exact history

| Current actual row | Its retained predecessor | Current-to-predecessor carry | Width |
|---|---|---|---|
| [10,4,17,10] | [5,2,8,15] | Nongrowing | W |
| [5,2,8,15] | [2,11,3,17] | Nongrowing | W |
| [2,11,3,17] | [1,5,11,18] | Nongrowing | W |

The successive canonical clocks are k−1, (k−1)−1, and ((k−1)−1)−1. The proof does not replace any of these with an independently chosen local history. At the terminal actual row, the incoming [1,5,11] cap forces the fourth column to be at most17, contradicting18.

## Terminal scalar boundary

The third-column proof retains `b=(x+c)/10` and `11=(x+a)%10+(4+9*a+b)%10`, with x≤18 and binary a,b,c. Its four a/b branches force the following exact result; c remains under its stated bound throughout.

| a | b | Forced x |
|---|---|---|
| 0 | 0 | 7 |
| 0 | 1 | 16 |
| 1 | 0 | 7 |
| 1 | 1 | 16 |

Consequently the delayed fourth summand `(7+9*b+c)%10` is at most8. Adding a remainder at most9 yields the inclusive cap17. This is a proof-body inspection of the explicit finite split; no scalar enumeration program was executed by the reviewer.

## 1. Current immutable source and audit

The actual source716125 and original audit in that same core retain20587 and1682 bytes through authorc9cf808c and final5ee345. The three full declarations, all private helpers and every proof body were inspected. Author74 source/API checks,21 literal-origin checks and9 scalar observations are attributed separately and were not executed here.

## 2. Accepted direct interfaces

The only Lean imports are the accepted Foundation and PrefixObstruction sources. Canonical value injectivity identifies columns of two canonical representations of the same value and width; decimalLength_of_canonical identifies widths. The canonical predecessor therefore retains the actual orbit196 clock and is not an arbitrary local array.

## 3. Seventeen exact private donors

Twelve helpers from Task33, three from Task26, one from Task25 and one from Task29 are exact complete declaration copies, including hypotheses and proof bodies. All four donor source reviews are genuine and native-pending. Their whole mathematical suites were not replayed and are not added to the independent count.

## 4. Positive-clock and width boundary

The retained accepted width bound gives2*W≤k+7. At W≥5 this implies k>0 without an extra caller. actual_predecessor selects a canonical row at k−1 with source widthL≥4 and a complete column join for every index belowW. This makes all index0…3 uses legitimate.

## 5. Terminal incoming prefix forces growth

For incoming[1,5,11], the no-overflow lower bound would make the outer column at least2, contradicting1. Thus the source grows. The head is10 and its first low carry is1. The reflected carriesa,b,c are the SAME source carries atL−1,L−2,L−3 and each is binary.

## 6. Complete terminal third-column scalar

The accepted one-five second-column helper givesp1=4+9a and the next low carrya. The new scalar retainsb=(x+c)/10 and11=(x+a)%10+(4+9a+b)%10. It splits botha andb into0/1, retaining all four cases and both allowedc values; the exact result isx=7+9b. No wrap case is discarded.

## 7. Inclusive terminal fourth bound

The delayed fourth contribution is(7+9b+c)%10, which is at most8 for the retained binaryb,c. The other remainder is at most9. Their sum is therefore at most17, including equality. No assumption on the current fourth column or a stronger unsupported≤16 cutoff is introduced.

## 8. Actual lift preserves the same column join

The actual incoming cap applies its physical theorem to columnSum of the canonical predecessor at the exactk−1 clock. The same hjoin transports the first three premises and the fourth conclusion. It needsW≥5 and no additional external clock or growth premise.

## 9. First growing alternative is impossible before the fourth column

A growing source of[10,4,17] has first coefficient9, low carry0 and reflected carry1. The second source coefficient is14 with next low carry1. Its delayed third summand is at most5 and the other remainder at most9, so output17 is impossible. The fourth-column premise is not used to force this nongrowing transition.

## 10. First exact nongrowing profile

The retained no-overflow cell equations force[10,4,17,10] to come from[5,2,8,15]. Before columns1,2,3 the low/reflected carry pairs are respectively(0,0),(0,0),(0,1). The last cell forces15; all quotient equations and bounds remain present.

## 11. Second exact nongrowing profile

The literal[5,2] growth exclusion forces no overflow. Cells then force[5,2,8,15] to come from[2,11,3,17], with low/reflected states(0,1),(1,0),(0,1) before columns1,2,3. The outgoing carry facts of each cell feed the next cell of this same source.

## 12. Third exact nongrowing profile

The literal[2,11,T≤7] growth exclusion applies atT=3. Cells force[2,11,3,17] to come from[1,5,11,18], with states(0,0),(0,1),(1,1) before columns1,2,3. The last coefficient18 is allowed by the physical coefficient bound, so the eventual contradiction must use the actual incoming cap.

## 13. All three actual-history transports retain width

Each wrapper obtains the actual canonical predecessorp, its full next-column join and hnext. The proved zero final carry givesL=W by nextWidth; substitution retains the originalW≥5. The next wrapper consumes exactly thatp at k−1. The resulting clocks arek−1,(k−1)−1 and((k−1)−1)−1, with unchanged original width.

## 14. Terminal actual contradiction

At the final retained actual row[1,5,11,18], the previously proved actual cap gives fourth≤17. Its canonical history andW≥5 satisfy every cap premise. This contradicts the retained equality to18; no independent local witness is substituted into the chain.

## 15. Full imported API contract

The three raw public types have198,212 and220 bytes and7,8 and9 explicit callers. Each imported example preserves its full raw type byte-for-byte. All four standard public/expanded raw/trimmed maps, argument orders and three source/audit axiom commands agree.

## 16. Claim boundary and source-only status

The result excludes actual canonical orbit196 rows of width at least5 with prefix[10,4,17,10]. It does not assert occurrence, eliminate other frontier families, prove all widths, give a global descent, or resolve P196. Native acceptance and Lean elaboration remain pending; no source correction was requested.

## Evidence and limits

The packet preserves24 complete ordinary immutable references, including whole Foundation/Prefix interfaces, all four donor sources and their genuine reports, current source/audit/API and author custody records. The reproducible checker binds the full declarations, raw types, exact donor bodies and the stated carry/clock obligations. The author numerical program is present only as ordinary text. No author suite, original terminal, saved log, archive, opaque object, accepted proof replay, Lean compiler, native verifier, ref or workflow operation was used. Actual compilation is still required before native acceptance.
