# Exact successor-prefix exclusion [10,1,18]

Status: complete Lean source, source-only; canonical compilation/replay/audit pending.
Source: be2c8f0ab9e5c1969882fe4f3014ea721692a2b1 (6421 bytes).
Module: P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion
Sole import: P196.Foundations.LychrelDigitSums
Ordered audit: ten_one_eighteen_not_next_columns

## Public claim

For the SAME function a, width L >= 3, 和 Admissible L a, if the actual nextColumns a L has coefficients10 和1 at positions0 和1, its actual coefficient2 is not18. The terminal carry is not supplied as an extra premise: its actual bit bound gives the exhaustive nongrowth/growth split.

This is a predecessor obstruction for the literal successor prefix. It does not assert actual196 occurrence, a classification of all longer histories, or a new automaton/table.

## Bounded prior-work lookup

The code searches read the indexed default source commit12dc1755e0a2c2ae3a585de7df88a44a18bb52bf. Sixteen bounded queries included literal forms "10,1,18", "10, 1, 18", ten_one_eighteen, combinations with nextColumns/no_predecessor, nearby10618 ancestry, 和 PrefixK45.

The exact literal hits found here were interior substrings in seven-column rank rows, an interior positive-sample word, 和 the unfiltered short admissible-word data [10,1,18,1,10]. Those hits do not state this universal outer-prefix successor exclusion.

The full NewK4Final source was read at:
lean/P196/PrefixK45/NewK4Final.lean
blob f4c9df1f245ce73f08db021ba26b71937fba1233.
Its ancestry_* 和 no_196_* public statements explicitly require PalStartsL on palindrome digits. They cannot be applied to an arbitrary admissible paired successor with the three coefficients in this theorem.

Zero's bounded retained-source/API lookup also found no exact accepted generic [10,1,18] predecessor exclusion. Nearby [10,6,18] 和 [10,15,18] discussions do not supply this statement. This is bounded deduplication evidence, not a global novelty proof.

## Exact reused Foundation APIs

Foundation source read: 8a865176625283648a8a20dd2411ed77670eb0a2.

- DecimalDigits.carry_bounded supplies every actual carry bit through the terminal cut.
- FoldedDecimal.folded_carry_transition supplies the actual backward quotient at source columns0 和1.
- FoldedDecimal.next_column_no_overflow supplies the exact nongrowth emissions at0,1,2.
- FoldedDecimal.next_column_overflow_outer supplies the growth outer equation.
- FoldedDecimal.next_column_overflow_interior supplies the growth emissions at1,2.
- The low quotients at1,2,3 are the literal recursive carry definition.

All bounds 和 quotient/emission equations concern the SAME a. There is no freely chosen inlet.

## Nongrowth argument

Write x_i=a i, l_i=carry a i, 和 h_i=carry a(L-i). Admissibility bounds x_i by18 和 every in-range carry by1. Initially l_0=0 和 h_0=0.

At position0:
l_1=x_0/10,
0=(x_0+h_1)/10,
10+10*l_1=2*x_0+h_1.
These force x_0=5, l_1=0, h_1=0.

At position1:
l_2=x_1/10,
0=(x_1+h_2)/10,
1+10*l_2=2*x_1+h_2.
These force x_1=0, l_2=0, h_2=1.

If position2 emitted18, its actual equation would be
18+10*(l_3+1)=2*x_2+h_3,
l_3=x_2/10,
x_2<=18, h_3<=1.
This is impossible: l_3=0 bounds x_2<=9, while l_3=1 would require2*x_2+h_3>=38 despite its upper bound37. The private scalar proof uses ordinary Omega with the actual quotient.

## Growth argument

Initially l_0=0 和 h_0=1. The outer equation
10+10*l_1=x_0+1
with x_0<=18 forces x_0=9,l_1=0. The backward quotient
1=(9+h_1)/10
then forces h_1=1.

At position1:
l_2=x_1/10,
1=(x_1+h_2)/10,
1+10*(l_2+1)=x_1+10.
These force x_1=11,l_2=1.

If position2 emitted18, the shifted reflection equation would be
18+10*(l_3+1)=x_2+11+1+h_2,
l_3=(x_2+1)/10.
Equivalently x_2+h_2=16+10*l_3. The case l_3=0 has x_2<=8, contradicting the right side16. The case l_3=1 has right side26, exceeding x_2+h_2<=19. Larger l_3 is excluded by the same quotient bound.

The source explicitly normalizes the growth high cuts L-1+1=L 和 L-2+1=L-1. It does not accidentally use the nongrowth reflection at the third column.

## Width boundary

L>=3 ensures0,1,2<L 和3<=L. The actual high cuts L-1,L-2,L-3 are all valid carry positions; L-3 may equal0. The proof retains the actual carry at that boundary. No disjointness of the low/high windows or lower boundL>=4 is assumed.

The theorem does not require the middle-even admissibility component in its scalar argument; retaining the standard Admissible interface supplies the actual global bounds 和 symmetry needed by the imported formulas.

## Usefulness 和 limitation

Zero reports that its constructed odd five-layer family's earliest source has fixed prefix[10,1,18], unchanged by insertion at cut6. Once this exclusion is accepted, one more supplied admissible predecessor of width>=3 is incompatible with that specific fixed-prefix source. Its five specified outgoing edges remain valid.

This does not remove either entire parity family. Root's separate saved-graph report64c2358ab85a4f367531d1f70fb326d5e6daa785 retains alternative initial prefixes[10,10,18] 和[10,1,9] supporting those families. That graph report was not recomputed here. No full-branch exclusion, general six-layer obstruction, or extra prefix theorem is claimed by this source.

## Execution boundary

Six private narrow scalar lemmas use ordinary Omega; the physical theorem uses the exact public Foundation APIs. No finite table, finite-word enumeration, inverse search, DP recomputation, or orbit calculation was performed for this result.

Native/compiler/replay/controller execution:0.
Artifact payload downloads:0.
Workflow dispatch/ref mutations:0.
