# Independent whole source/API review: exact [9,14,1,3] obstruction

**Outcome:** SOURCE_API_PASS_NATIVE_PENDING. No mathematical or current source/API blocker was found. This review binds source and audit at `1f3dfb70135fce9970965d9b5605928cfbe9f95b`, author final `d7f56f81fdb1d81c353c609eeef2cfeca8f99ec1`. It does not certify Lean compilation.

The complete candidate is `research/checkpoints/actual196-nine-fourteen-one-three-obstruction/sources/NineFourteenOneThreeObstruction.lean.txt`. The imported audit is the adjacent `sources/ImportedAudit.lean.txt`. The full immutable source, donor and author reference list is preserved in INPUTS.json.

## Exact mathematical scope

The source excludes an actual canonical row [9,14,1,3] of width at least5 through three nongrowing actual predecessors. At each edge, the same canonical witness returned by actual_predecessor is passed to the next theorem at its exact preceding clock.

| Target row | Forced nongrowing predecessor | Low carries at indices0–4 | High carries at L through L−4 |
|---|---|---|---|
| [9,14,1,3] | [4,17,0,1] | [0,0,1,0,0] | [0,1,0,0,1] |
| [4,17,0,1] | [2,8,10,0] | [0,0,0,1,0] | [0,0,1,0,0] |
| [2,8,10,0] | [1,4,5,0] | [0,0,0,0,0] | [0,0,0,0,0] |

All growing alternatives are excluded independently. The terminal [1,4,5,0] row has no admissible predecessor of width at least4. Consequently the family [9,14,1+9a,3+9v], with bounded bits a,v, satisfies only the asserted cut **a=1 or v=1**. The three remaining bit cases are still open.

## Mathematical and API findings

### F01: Whole immutable candidate and declared scope

All 39 declarations in the 28,593-byte source and the complete 3,173-byte imported audit were inspected. The current core has eight source records plus a separately integrated prior RootF review; author and receipt children do not change candidate bytes.

### F02: Foundation-only interfaces and positive outer column

The complete ordinary Foundation blob 8a865176625283648a8a20dd2411ed77670eb0a2 matches the accepted source identity. Admissible is 0<L ∧ 0<q0 ∧ boundedness ∧ reflection ∧ central parity, so ha.2.1 is precisely the positivity needed by the terminal nongrowing contradiction.

### F03: Literal donor reuse and reviewer independence

All 21 private declarations match their complete actual donor bodies. Eighteen come from the two accepted 9/14 source templates; three come from the reviewer's earlier Task52 source. The candidate imports none of those modules, and the previously authored utilities receive no new independent proof credit.

### F04: Two new nongrowing carry cells

NgCell x 0 1 0 forces x=10,a=1,b=0; NgCell x 1 0 1 forces x=0,a=0,b=0. The source splits both bounded carry parameters before solving the exact quotient/emission constraints. These are universal scalar statements, not assumptions that a particular reflected carry index is distinct.

### F05: Growing second column into [1,4]

After outer1 fixes predecessor outer10 and low carry1, b=floor((x+c)/10) together with (x+1)%10+(10+b)%10=4 selects x=3+9b. Both b and c cases remain covered and the low carry is transported by the literal affine_low_carry lemma.

### F06: Growing third column into [1,4,5]

The same high carry c and next carry d constrain c=floor((x+d)/10). Combining this with the delayed second residue gives x=2+9c in both earlier b arms. The source splits b,c,d explicitly and uses the same p and L in all transitions.

### F07: Growing third column into [2,8,10]

The literal second-column inverse gives p1=6+9b. The new third inverse uses c=floor((x+d)/10) and the target10 emission to obtain p2=4+9c, retaining both earlier b cases. No independent physical word replaces the actual predecessor.

### F08: Positive fourth emission after an affine middle column

For 2≤r≤8, b,c≤1, the delayed residue (r+9b+c)%10 is positive: for b=0 its argument is in [2,9], and for b=1 the argument is in [11,18]. Its sum with another nonnegative residue cannot be zero. This supplies the final contradiction at r=2 and r=4.

### F09: Physical [1,4,5,0] obstruction

The nongrowing case forces p0=0 from target outer1 and the exact NgCell, contradicting Admissible positivity. Carry boundedness turns the complementary case into carry p L=1; the growing inverse gives [10,3+9b,2+9c] and F08 excludes fourth0. The theorem applies to every admissible source of width L≥4.

### F10: Growing alternatives for [9,14,1,3] and [4,17,0,1]

Growing into [9,14] fixes [18,5+9b] and a delayed residue at least4, incompatible with third1. Growing into [4,17] fixes predecessor outer13; second emission is at most9+4=13, incompatible with17. The literal accepted-template lemmas are applied to their exact hypotheses, not to a differently stated fourth-column theorem.

### F11: First nongrowing edge and carry vectors

[9,14,1,3] forces the SAME predecessor [4,17,0,1], low carries [0,0,1,0,0] and high carries [0,1,0,0,1]. The two interior cells use ng_0_1_14 and ng_one_zero_one; the last high carry remains1.

### F12: Second nongrowing edge and carry vectors

[4,17,0,1] forces the SAME predecessor [2,8,10,0], low [0,0,0,1,0] and high [0,0,1,0,0]. The third and fourth cells use exactly the two new scalar lemmas; no carry boundary is dropped.

### F13: Third nongrowing edge and terminal row

[2,8,10,0] forces [1,4,5,0] with all five low and high carry entries zero. Its growing alternative is separately excluded by F07/F08 before the actual contradiction calls the physical terminal result.

### F14: SAME actual orbit clocks and canonical representation

Each of the four actual lifts first establishes a positive clock from 2W≤k+7 and W≥5, then obtains Canonical(orbit196(k−1)) p L and the full current column join. Each nongrowing link proves L=W from nextWidth and passes that very p at clock k−1 to the next exclusion. No unrelated predecessor choice or orbit seed enters.

### F15: Width boundaries and overlapping reflected positions

All physical transitions only use i=0,1,2,3 with i<L from L≥4. Nongrowing L=W retains W≥5 for each next actual lift. The arguments impose carry equations on the same function and do not assume low/high indices are disjoint; possible narrow-width overlap can only add constraints.

### F16: Precise final carry-bit cut

The final theorem retains the original actual canonical d,k,W and the exact bit bounds a,v≤1. If neither bit is1, their bounds give a=v=0 and the exact excluded row. The conclusion is only a=1 ∨ v=1; cases (1,0),(0,1),(1,1) are retained, with no occurrence claim.

### F17: Complete six-endpoint API and imported audit

All raw public/audit maps and trimmed public/audit maps agree byte for byte. Raw byte lengths are 202/217/218/218/218/286; explicit callers are 8/9/9/9/9/13. Every audit example applies the corresponding full theorem with exactly the declared ordered parameters.

### F18: Source-only qualification and future native diagnostics

No by_contra, proof placeholder, native_decide, or measured failing two_eleven helper occurs. All six axiom-print requests are in the audit; the main source has no axiom-print commands. A gate that requires source-stage axiom output needs an explicit diagnostic adapter before admission. No Lean parse/kernel result, observed axiom output, scalar census, original replay or native acceptance is claimed.

## Native boundary

The main source contains zero `#print axioms` commands; the imported audit contains exactly six. This is recorded as an admission requirement for any future gate that expects source-stage axiom diagnostics, without changing the mathematical source under review. Both complete files remain uncompiled in this review. Actual parse success, kernel acceptance and allowed-axiom output remain future checks.

The author result162/0 is attributed, not rerun. No scalar census was performed for either the source author packet or this independent review. The 21 literal private utilities were checked against complete actual donor texts; no accepted proof or old suite was executed.

## Reviewer role

The reviewer previously authored the Task52 source that supplies three literal utilities, and independently reviewed the motivating terminal4/13 family. Those roles are disclosed in REVIEWER_QUALIFICATION.json. The new Root-authored obstruction, all 18 new declarations, full current source and six imported interfaces were independently inspected. There is no claim that P196 is resolved.
