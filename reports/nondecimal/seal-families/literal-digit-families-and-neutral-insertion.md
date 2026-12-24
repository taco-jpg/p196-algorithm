# Literal Seal digit families and carry-neutral insertion

**LEAN-VERIFIED.** This package converts the carry-neutral insertion lemma and the complete displayed base-11, base-17, and base-26 constructions in `reports/nondecimal/seal-families/exact-carries-and-decimal-obstruction-paper.md`. It contains nine modules and 53 registered endpoints. These are formal proofs of the known nondecimal families, not new Lychrel discoveries.

## Exact source scope

The paper writes a phase, most significant digit first, as

\[
 A\,x^n\,B\,y^n\,C,\qquad n\ge0,
\]

where the two outside blocks have equal length and the two repeated digits satisfy \(x+y=b-1\). Lean's existing arithmetic uses least-significant-digit-first lists. `ofMS` reverses the three fixed blocks and exchanges the repeated digits, while `printed_word` proves that reversing the resulting formal word gives the paper's literal expression. This is an explicit orientation theorem, rather than an informal identification of two encodings.

The `Legal` predicate states the source's equal outside lengths, complementary digits, valid fixed digits, base at least two, and a nonzero leading digit. Zero-length variable bands are allowed. Trailing zeroes are retained in the complete list, including when they become leading zeroes in the reversed addend. `word_canonical` and `word_positive` prove canonical representation and strict positivity for every legal phase and every natural parameter.

The older `Agent213KnownBaseMechanisms` certificates supplied related coefficient-template constructions with their own length constraints. They did not by themselves establish equality with every displayed source digit family, including parameter zero. This package supplies that missing literal-family bridge and reuses the already verified normalizer and neutral-band lemmas.

## Complete neutral insertion

In least-significant-first orientation, write a phase as \(Lx^nCy^nR\). Its symmetric coefficient word has the exact form

\[
 (L+\operatorname{rev}R)\,(b-1)^n\,
 (C+\operatorname{rev}C)\,(b-1)^n\,
 (R+\operatorname{rev}L).
\]

Here addition of equal-length blocks is coefficientwise. `pairs_word` derives this identity from the literal input, using the existing `PaperRegularFamily.pairs_band` theorem. Normalizing the first, central, and last fixed coefficient blocks defines the actual carries \(\alpha,\beta,\gamma\). `phase_carries` proves that each is binary. No carry value is supplied as an assumption.

A run of coefficients \(b-1\) passes its entering carry unchanged: entering zero emits the digit \(b-1\), while entering one emits zero. This holds also for an empty run. `neutral_insertion` applies the existing unbounded neutral-band normalization theorem to the three actual blocks and both runs. Its output includes the terminal carry exactly when it is nonzero.

`output_canonical` handles both possibilities for the terminal carry. With overflow, the appended digit is one. Without overflow, the positive final input coefficient forces the last normalized digit to remain positive. Thus the output is the complete canonical digit list, not merely a padded list with the correct numerical value. The public theorem `ordinary_neutral_insertion` states

\[
 \operatorname{digits}_b\bigl(T_b(\operatorname{val}_b(W_s(n)))\bigr)
 =W_{\operatorname{outPhase}(b,s)}(n).
\]

The normalizer, ordinary reverse-and-add semantics, digit inversion, binary-carry bound, and final-digit estimate are imported from the existing A120 development. The proof does not introduce a second implementation of ordinary addition.

## Literal phase and carry certificates

`Data.lean` encodes precisely the six printed phases for base 11, the six for base 17, and the four for base 26. Each finite phase table has three checked properties: legality; the exact normalized successor and its regrouping; and a fixed pair of unequal reflected digits. The mismatch indices lie inside the fixed outside blocks, so the nonpalindrome witnesses remain valid independently of both variable run lengths.

There are three permitted regroupings, each proved as an equality of complete lists:

- A plain edge already equals the next phase at parameter \(n\).
- A shifted edge transfers one boundary copy of the repeated digit across the fixed central block. `word_slide` proves the exact equality, including the required last central digit.
- The final edge has one extra copy of each repeated digit. `word_grow` identifies it with the initial phase at parameter \(n+1\).

`EdgeOK` checks one of these actual equalities after normalization. `edge_word_step` and `edge_ordinary_step` then connect it to the full digit successor and the ordinary integer successor. In particular, the shifts in base 11 phase 2, base 17 phase 0, and base 26 phase 1 are checked explicitly; they are not inferred from numerical samples.

`Tables.lean` also preserves all 48 printed fixed-block carry strings, three for each of the 16 phases. For bases 11 and 17, the source prints outgoing bits and separately specifies the entering carry; the formal complete list prepends that entering bit. The base-26 source already prints the complete entering-and-outgoing list, which is retained directly. `TableMatches` compares these literal lists with the existing `Paper213.carries` function and checks the three terminal block carries. `table_columns` transfers them to the existing actual column equations. The fixed carry computation is therefore shared with the earlier proof library rather than reimplemented.

The finite table proofs use kernel-checked `decide`. They contain no horizon simulation, externally trusted computation, or independent recurrence assumptions. The arbitrary run length is handled by the symbolic insertion theorem.

## Every ordinary time and every initial phase

`Cycles.lean` proves the generic passage from an exact finite growing phase cycle to an ordinary orbit. For a cycle of period \(p>0\), starting at phase zero with parameter \(n\), the public theorem is

\[
 T_b^t(W_0(n))
 =W_{t\bmod p}\!\left(n+\left\lfloor t/p\right\rfloor\right)
 \qquad(t,n\in\mathbb N).
\]

The proof first derives the prefix itinerary and one complete return from the checked edges, then proves arbitrary full rounds, and finally divides any ordinary time into full rounds and a remainder. It assumes no future orbit equality. Combining this formula with the canonical-word theorem gives equality of the complete digit list at every ordinary time as well as equality of represented integers.

The concrete return periods are 6, 6, and 4 in bases 11, 17, and 26. Each return increases both displayed run lengths by one. The fixed reflected mismatches prove nonpalindromicity of every phase at every parameter. `cycle_lychrel` therefore proves the all-time result, including time zero. `every_phase_lychrel` additionally proves the result when the initial seed is any displayed phase, by identifying it with its actual position in the phase-zero orbit.

The specializations expose `return11`, `return17`, `return26`; exact integer and digit itinerary theorems `orbit11`, `orbit11_digits`, and their counterparts; strict positivity and canonical digits for every phase; and `lychrel11`, `lychrel17`, `lychrel26` with the corresponding every-phase results. All are quantified over every \(n\ge0\).

## Module map

| Module | Responsibility |
|---|---|
| `Model` | Literal phases, actual block normalization, legality, binary carries |
| `Insertion` | Neutral bands, positivity, canonical input, witnesses, exact regrouping |
| `CanonicalOutput` | Source orientation and complete canonical ordinary output |
| `Data` | All 16 literal phase definitions and finite transition certificates |
| `Cycles` | Exact all-time growing-cycle semantics and every-phase nonpalindromicity |
| `Traces` | Existing complete carry lists and actual column equations |
| `Tables` | All source fixed-block carry strings |
| `Specializations` | The three complete ordinary-orbit families |
| `Main` | Registered endpoint axiom audit |

## Verification and limits

All nine modules compile with Lean 4.19.0. The 53 endpoint axiom audits contain only the permitted standard axioms. An independent read-only semantic review checked the complete source phase strings, all carry strings, zero-length bands, leading and trailing zeroes, regroupings, exact orbit formula, and every-phase conclusion, and found no source-scope gap. The repository's isolated `tools/verify.py --changed` gate performs independent kernel replay before publication.

The regular power-of-two construction and the bounded neutral-coefficient obstruction are covered separately by `PaperRegularFamily` and `Paper213`. The source's unreconstructed base-20 example is not a proved statement supplied by this package. Nothing here asserts a decimal Lychrel instance or rules out a different decimal carry-neutral construction.
