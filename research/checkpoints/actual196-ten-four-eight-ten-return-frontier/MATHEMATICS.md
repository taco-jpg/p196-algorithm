# Task43: actual[10,4,8,10] with both incoming widths

## Verification status

Current source c6b70837e51d03fb0a1c9619579eb038e4d5c77c is SOURCE_ONLY_UNCOMPILED. It contains three complete proposed Lean theorems and three full imported audit examples. Returned author checks cover exact source/API correspondence, provenance, complete type transport, five compatibility frames and twelve stated fixed cells. They do not establish Lean compilation or independent source/API approval. P196 remains undecided.

This is the previously reserved Task35 b=0,c=1 port. The first growing branch survives its fourth-cell equation, so Task37's fourth1 growing obstruction is not reused.

## Complete public interfaces

| Endpoint | Raw type bytes | Explicit callers |
|---|---:|---:|
| actual196_one_five_ten_fifteen_incoming | 1250 | 9 |
| actual196_ten_four_eight_ten_incoming | 1644 | 9 |
| actual196_ten_four_eight_ten_return_frontier | 4664 | 9 |

The raw convention includes the separator immediately before the proof delimiter. All four full/raw public/expanded maps occur in API_BINDINGS.json. The original8548-byte audit and all three public proof bodies are unchanged by the compatibility correction.

## SAME first predecessor: both alternatives

The actual-predecessor construction chooses one canonical p at clock k-1 and widthL. It retains Admissible data, the nextWidth equality and every-column join into the given actual d. Only the final carry of that same array is split.

| Case | Width | Prefix | Low carries | Reflected carries |
|---|---|---|---|---|
| NG | L=W | [5,2,4,5] | [0,0,0,0,0] | [0,0,0,0,0] |
| G | L+1=W | [9,14,3+9*aG,7+9*bG] | [0,0,1,aG,bG] | [1,1,aG,bG,cG] |

All growing bits are bounded by1. Canonical and Admissible preserve any central overlap of these indices. The theorem does not assert that arbitrary choices of the displayed bits are physically realizable or occur in orbit196.

The NG row follows from four exact zero/zero paired cells. For G, output10 forces source9, first low carry0 and reflected carry1; output4 then forces source14 and low carry2 equal1. The literal existing third scalar gives3+9*aG. The new fourth scalar uses

10 = (x+aG)%10 + (3+9*aG+bG)%10,
bG = (x+cG)/10,

and derives x=7+9*bG by explicit binary cases. The quotient and all bits are retained. This branch is compatible with the target fourth10 and stays in the public disjunction.

## Width boundaries from the actual source

The NG source has second2, third4 and fourth5. At source width4, reflection equates second and third; width5 equates second and fourth; width6 equates third and fourth; width7 makes fourth5 a central odd column. These cases are excluded, so its width is at least8.

The G source widths4,5,6 respectively equate fourth7+9*bG with first9, second14 or third3+9*aG. Each equality is impossible for the bounded bits, giving source width at least7 and targetW>=8.

These arguments use actual source symmetry and parity, not a finite orbit census or a relaxed graph.

## Conditional SAME NG continuation

The full theorem retains the entire first incoming theorem. The following payload is appended only under carry(columnSum p L)L=0 on its original witnessp.

| SAME row | Exact clock | Width | Prefix | Low | Reflected |
|---|---|---|---|---|---|
| p | k-1 | W | [5,2,4,5] | [0,0,0,0,0] | [0,0,0,0,0] |
| q | (k-1)-1 | W | [2,11,1,12] | [0,0,1,0,1] | [0,1,0,1,1] |
| r | ((k-1)-1)-1 | W | [1,5,10,15] | [0,0,0,1,1] | [0,0,1,1,1] |
| s | (((k-1)-1)-1)-1 | W-1 | [10,4+9*aT,6+9*bT,9+9*cT] | [0,1,aT,bT,cT] | [1,aT,bT,cT,tT] |

Every row has its exact Canonical statement, Admissible array, overflow, nextWidth, all-index join and strict adjacent clock. The proof never substitutes a different witness merely because it has the same exterior prefix.

The reused five_two_forces_nongrowing gate selects q's incoming width. The reused two_eleven_small_third_forces_nongrowing gate selects r's incoming width. The new fixed paired cells are

NgCell x 0 1 5 a b => x=12, a=1, b=1,
NgCell x 1 1 12 a b => x=15, a=1, b=1.

Their x=9 wrapped cases would emit9 and0, respectively. Those cases are incompatible with targets5 and12; they are not silently excluded by an assumption x>=10.

## Terminal G family and correlations

The separate actual[1,5,10,15] endpoint takes its own SAME canonical predecessor. Outer1 forces growth. Existing scalars give source10, then4+9*aT, then6+9*bT. The fourth equation is

cT = (x+tT)/10,
15 = (x+bT)%10 + (6+9*bT+cT)%10,

with x<=18 and all bits bounded by1. If cT=0, the quotient gives x+tT<10. With bT=0 the emission forcesx9, then tT=0; with bT=1 it would require a remainder10. If cT=1, either bT value gives x8 or18, and the quotient excludes8. Hence

x=9+9*cT, bT<=cT, tT<=cT.

Native117 independently checked this scalar by direct algebra only. The consultation is recorded and is not presented as whole-source/API review.

Terminal source widths4,5,6 are excluded by reflecting fourth9+9*cT to first10, second4+9*aT or third6+9*bT. At targetW=8, its source width7 has central fourth9+9*cT; evenness forcescT=1. The full two carry vectors remain, retaining any further index-overlap relations.

The first G bits aG,bG,cG and terminal G bits aT,bT,cT,tT are separately quantified. Local a,b,c names occur in distinct scopes in the Lean type; no cross-branch correlation is introduced.

## Complete type transport

TYPE_EXTENSION.json retains the full1644-byte incoming parent and4664-byte child. The child's insertion replaces the parent's one final separator with a3021-byte suffix, for a net3020-byte extension. The inverse restores the exact original parent. Every original witness, join, width and branch remains literal.

The terminal1250-byte supplier type is also preserved. Its entire conclusion is transported in one simultaneous capture-avoiding substitution: k becomes(((k-1)-1)-1), d becomesr, and the supplier's existential p becomess. Only fixed indentation is added. The proof returns hterminal unchanged, preserving every bound, canonical row, carry and width8 guard.

## Compatibility and provenance

The mathematical source was first saved at b21da7e0675c9cfe3cbb675f3dfe22622711fa0d. Five private by_contra wrappers are replaced by explicit by_cases on the identical proposition, a direct positive proof, and False.elim with the original contradiction body. COMPATIBILITY_FRAMES.json contains the exact inverse.

All36 declaration headers,31 whole declarations, all3 public proof bodies/types, the complete audit, imports/options and type transports remain unchanged. Twenty copied private bodies stay literal; two copied bodies are expressly marked compatibility derivatives. Their old donor provenance is retained, without claiming current literal reuse.

Only Foundation and PrefixObstruction are Lean imports. The complete accepted union122 manifest is preserved as one ordinary external author-input file; the primary input and manifest describe exact assembly and hashes. Copied Task26/Task37 source bodies add no imports. Their separate whole-module genuine reports are reused without replay or native upgrade.

The minimal new native slice is therefore one module/three endpoints. The current frozen runtime cohort is unchanged. No original endpoint, archive, opaque object, ref or workflow is accessed.

## Remaining actual ports

The held Task24 interfaces concern actual[9,14,0] or actual[9,14,18]; they do not eliminate the first G third3/12 here.

Both surviving actual families remain open: first G p[9,14,3+9*aG,7+9*bG], and conditional terminal G s[10,4+9*aT,6+9*bT,9+9*cT]. This packet supplies complete actual-history reductions; it does not resolve P196 or assert occurrence of any displayed local family.
