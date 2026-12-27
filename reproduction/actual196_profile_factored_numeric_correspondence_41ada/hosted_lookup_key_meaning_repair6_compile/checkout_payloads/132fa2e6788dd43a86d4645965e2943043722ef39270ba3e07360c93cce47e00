# Native36 finite cut clause bridge

**Status: UNCOMPILED SOURCE DRAFT.** The direct CutExactness import 和 its LoopCut dependency are also uncompiled. No object, compiler receipt, official receipt, numeric clause instance, or current candidate is asserted.

## Missing obligation

CutExactness already supplies the semantic condition for every finite cut. The missing bridge is a finite disjunction of existing native atoms. The draft does not reprove its four equivalences, any rank bound, or any path theorem.

For a seed-free finite cut C, a pivot c0 in C, positive Rc keys R, 和 positive transition keys D, the new endpoint justifies:

```text
not Rc(c0) OR OR(Rc(r) for r in R) OR OR(T(d) for d in D)
```

For every original native edge entering C from outside, the coverage premise requires that R/D contain at least one of that edge's three positive atoms: predecessor Rc, input transition, output transition. CutSupport supplies a real entering edge whenever the pivot is true. Its three conjuncts are true simultaneously, so the selected atom satisfies the clause.

The exact native row, target representative, outside-source condition, 和 both transition roles are retained until this last projection. The seed-free premise is explicit. If the existing fixed-start constraints do not establish it, this endpoint cannot discard the seed alternative.

## Concrete transition projection

For a fixed native row/source pair, let the reference transition pair be (a0,b0), outside the target fiber of C. The draft defines existing transition keys from two finite lists:

- input destinations from the first-coordinate projection of that fiber, excluding a0;
- output destinations from the fiber's slice at first coordinate a0.

A target pair in C either has first coordinate different from a0, giving its input key, or lies in that slice, giving its output key. The second lemma proves every selected key false under the named reference pair: input destinations exclude a0, 和 an output destination equal to b0 would contradict the reference pair's exclusion from C.

The new source has three endpoints:

| Endpoint | Scope |
| --- | --- |
| finite_cut_cover_clause | Import CutSupport once to prove the covered finite clause |
| native_row_projection_covers | Two projected lists cover a fixed target fiber |
| native_row_projection_false | Those selected transition atoms are false under the explicit reference pair |

The first endpoint's statement 和 proof remain byte-identical to the preserved 3,354-byte initial draft. One exact insertion adds the concrete row-key definition, two proofs, 和 their axiom-print directives.

For a false reference Rc source, its Rc key can supply coverage directly. For a true outside source, the projection applies only when its reference output pair is outside the selected target fiber. A prospective source-SCC producer may propose that boundary property, but this packet contains no SCC algorithm. The final finite certificate must check it. No reference assignment exists in this packet.

## Exact native correspondence

The cached incoming-profile adapter uses:

| Semantic atom | Existing key |
| --- | --- |
| canonical Rc(i,a,b) | ('Rc', a, b, states[i]) |
| T(a,letter,p) | ('d', a, letter, p) |

Rc normalization must use the frozen 45-entry representative map before lookup. Source-group tuples contain integer representatives; Rc keys contain native state tuples. The theorem preserves every original source index i<45, even where several indexes alias one of the 27 stored Rc families.

Existing Group/Z/Y collectors cannot silently stand for entering-edge support. Their source unions can include cells inside C. Existing reverse/projection clauses do not add the missing outside predicate. The draft therefore uses Rc 和 d only; all 26 singleton source aliases, four Y-to-Z aliases, 45 finish sources, existing collectors, 和 DFA rows remain unchanged.

## Numeric boundary and accounting

Before any future emitter, a concrete certificate must bind the legal Native36 states, representative Rc keys, 19-letter transition domain, seed exclusion, exact finite coverage, existing positive ID inventory, 和 unchanged full closure record. ID lookup must not allocate variables. The reference-falsity claim additionally needs the explicit reference transition/assignment evidence.

The proposed clause introduces zero variables. Before deduplication, one pivot contributes one clause of length 1+length(R)+length(D). A shared covered cut supplies one such clause per listed pivot. A row projection contributes length(inputDests)+length(outputDests) keys. No cut or literal lists have been chosen, so no emitted counts are claimed.

This is a sound one-way clause consequence. It is not a Tseitin equivalence, a complete CNF encoding of CutSupport, an efficient-encoding theorem, or a claim that a particular clause separates the current constructor.

## Cached deduplication and custody

Root's retained CutExactness record contains its earlier scoped Issue505/default-branch deduplication. The additional cached search examined the current strengthened Native36 adapter tree 和 proof manifest. Defect independently reported no finite-cut/entering-edge encoder in that tree, 和 no semantic objection to the original cover draft. No fresh global search or Git request was made during the provider pause.

Source/API review of the concrete insertion, dependency acceptance, first strict compilation, 和 original same-object verification are pending. RankExactness's frozen official packet remains untouched. No network request, original-log read, archive read, AST/import/emitter, control, query, compiler, or proof call occurred.
