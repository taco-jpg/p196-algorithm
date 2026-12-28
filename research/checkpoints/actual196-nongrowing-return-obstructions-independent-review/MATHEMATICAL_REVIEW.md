# Genuine source and API review: NongrowingReturnObstructions

**SOURCE_API_PASS_NATIVE_PENDING.** This review binds the corrected source `2d06f1e02e00d5baf74dbf5e2ee0f155f152b2e9` and the original unchanged audit `ad984a4d02f95462cd2f392f5e0a88714d70750d`. The current source has not been compiled or accepted by Lean.

The review contains **86 independent source/API/provenance checks**, **19 report-contract checks**, and ten substantive mathematical or transport findings. The original author's 61 checks are attributed separately and were not rerun. No scalar enumeration or graph census was repeated.

## Participation disclosure

The reviewer previously supplied bounded scalar consultation on the one-five terminal ingredients in the abandoned Task18 universal-cut draft, including the terminal [1,5,12,0] obstruction. The later Task19 pair and actual-history request had remained queued. The reviewer did not author or edit the current Task19 source.

This review independently inspects the current five complete proof bodies, actual-history transport, both retained third-column alternatives, full fourth-cell equations and complete imported types. The previously consulted terminal ingredient is not represented as wholly independent mathematical authorship. The Root one-five scalar donor also retains its earlier review attribution.

## The fourth-column lower bound

The first public endpoint assumes one Admissible source of width at least four whose output begins [1,5,12]. Head 1 excludes nongrowth by the accepted no-overflow exterior bound. In the growing arm, the exact head relation and reflected carry transition give source head 10 and low carry 1.

Let the same source's reflected carries at L-1, L-2 and L-3 be a, b and c. The second output 5 and its reflected transition force source second 4+9a. The forward quotient then gives low second carry a. The third output 12 forces source third 8+9b, and its forward quotient gives low third carry b.

The fourth output is
`(sourceFourth+b)%10 + (8+9b+c)%10`.
For binary b and c, the reflected term is at least seven. The other term is nonnegative. The proof keeps both values of every carry and establishes a lower bound; it does not claim that the surviving fourth-column values occur.

The corresponding actual endpoint selects a canonical predecessor at k-1 and transports the local conclusion through its complete next-column map.

## The [11,18] obstruction

In the nongrowing branch, the first cell with output 11 fixes source head 5, low1=0 and high1=1. At the second cell, a source below ten is forced to the wrap case x=9 with the next high carry 1, which emits 9. A source at least ten emits 2x+b-20, at most 17 because x<=18 and b<=1. Output 18 is impossible.

In the growing branch, the necessary head constraints under the assumed target head 11 force source head 10 and low1=0. These are consequences inside a contradiction argument, not an asserted physical realization. The second emission becomes a remainder below ten plus a reflected remainder at most one, so it is at most ten. It cannot equal 18.

The actual obstruction applies this incoming statement to a predecessor selected from the supplied canonical actual row. The width and clock conditions guarantee that such a predecessor is available.

## The same actual predecessor in the final endpoint

An actual [2,11,9] row with W>=5 cannot have W=5: its index-two central column would have to be even, whereas it equals 9. Thus W>=6.

The final proof selects one canonical predecessor p at k-1, width L, together with its Admissible folded columns, exact nextWidth and the full join to the target. In its growing alternative, L+1=W and therefore L>=5. Head 2 forces the same p's first column 11 and low carry 1. Output second 11 and the same reflected transition force its second column 18.

The contradiction is obtained by calling the already proved **actual** [11,18] obstruction on `(k-1), L, p, hcanP, hL5`. This is the decisive history check: the proof uses the very predecessor selected from the actual orbit. It does not replace actual occurrence by an arbitrary Admissible physical profile.

After nongrowth is established, exact nextWidth yields L=W. The same canonical witness p remains in the exported existential.

## Both third-column alternatives and the fourth cell

The nongrowing first two cells give source columns 1 and 5, low carries 0 and 0, and reflected carries 0 and 1. The third cell with target 9 has both alternatives:

- source third 9, low3=0, high3=1;
- source third 14, low3=1, high3=1.

The source writes these as 9+5s with s equal to that same predecessor's low third carry. It does not erase the wrap alternative.

The fourth witnesses are also tied to the same source: x is its fourth column, a its low fourth carry and b its reflected fourth carry. The complete exported histories are low [0,0,0,s,a] and high [0,0,1,1,b]. The theorem retains
`a=(x+s)/10`,
`1=(x+b)/10`, and
`targetFourth+10(a+1)=2x+s+b`.

These constraints remain conjoined with Canonical at k-1, Admissible, nongrowth, exact same width, all-column joins and the strict clock inequality. No separately chosen witness replaces p.

## Complete imported API

The five imported examples exactly reproduce the five source types. All four complete full/raw maps are present in COMBINED_REVIEW.json. Their explicit argument counts are **7/6/8/7/8**.

The raw UTF8 type sizes are **197/147/211/165/1125 bytes**. The corresponding trimmed full types are **191/141/205/159/1119 bytes**. The distinction is the original leading newline/indentation and final separator space; there is no type weakening.

## Resolved source correction and donor custody

The original source used `norm_num at hcentral` at the central-parity contradiction. The pinned project uses Lean v4.19.0 with the two supplied imports leading to Std and no NormNum extension. The author published the exact replacement `omega` after rewriting the central column to 9.

The correction deletes exactly 15 bytes. Only the private width-six helper changes. All five public proof bodies, all four type maps, all caller vectors and the 2,802-byte original imported audit remain literal.

All twelve utility declarations match the complete Root 7db donor. The one-five second scalar matches Root cd275. The two named valid scalar declarations copied from the excluded failed draft match literally; the failed universal conclusions are neither imported nor invoked. A reviewer-only extraction correction removed a following declaration's doc comment from the range assigned to high_transition. No proof byte changed in that correction.

## Reproduction and limits

`INPUT_REFERENCES.json` names 14 complete ordinary inputs totaling **408,657 bytes**. The exported checker reconstructs the types and callers, verifies complete pins and source authority, checks the unique repair and donor equality, and binds the precise actual-history call and fourth-cell output.

Run the read-only wrapper from a repository that already contains the pinned objects:

```sh
node research/checkpoints/actual196-nongrowing-return-obstructions-independent-review/reproduce.mjs /path/to/existing/repository
```

The returned exported JavaScript checker and report checker are executed in the available orchestration runtime. The Node/Git wrapper is source-inspected; it is not executed in the failed local executor. The wrapper reads existing Git blobs without lazy fetching or mutation. It never executes the author enumeration, receiver, original parser, Python or Lean.

The five statements remain conditional source proofs. They do not establish occurrence, a closed finite return family, a universal nongrowing-F contradiction, or a resolution of original196. The surviving [1,5,14,x] and [1,5,12,9] ports remain outside this module's conclusions.
