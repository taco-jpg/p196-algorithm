# Number-of-nines inverse bound — mathematical draft

Status: **SOURCE_ONLY_UNCOMPILED**. No new endpoint is Lean-verified at this checkpoint.

## Existing semantics and prior results

The unchanged namespace `P196.Agent9.InverseFibers` supplies the exact decimal folded no-overflow relation, the forward count recurrence, the duplicate-free inverse enumerator, and its bridge to `Agent8.stepWord` on even mirrored coefficient words. All of these are prior work. The exact source and historical build-log identities are in `dependencies.json`.

For a target half-word \(s\), let \(k(s)\) be the number of its coefficients equal to \(9\). This counts occurrences, including separated occurrences. It is not the length of a block of nines.

The proposed new statements are
\[
  \operatorname{inverseCount}(s)\le F_{k(s)+1},
  \qquad
  |\operatorname{canonicalPreimages}(s)|\le F_{k(s)+1},
\]
with \(F_0=0,F_1=1\). No restriction on the total length is needed.

## Invariant

Write \(U=a+d\) and \(V=b+c\) for the two aggregated exact carry-path counts. The existing theorem `advance_formula` gives:

- Output \(9\): \((U,V)\mapsto(V,U+V)\).
- Other odd output: \((U,V)\mapsto(V,U)\).
- Interior even output: \(U,V\) are unchanged.
- Outputs \(0\) and \(18\): componentwise deletion only.

After charging \(k\) occurrences of \(9\), maintain the symmetric envelope
\[
 U\le F_{k+1},\quad V\le F_{k+1},\quad U+V\le F_{k+2}.
\]
A non-nine preserves this envelope, including a swap. For a nine, the next first component is bounded by \(F_{k+1}\le F_{k+2}\), the next second component by \(F_{k+2}\), and the next sum by
\[
 V+(U+V)\le F_{k+1}+F_{k+2}=F_{k+3}.
\]
The source proves this for an arbitrary starting count vector already satisfying the envelope. Applying it to the unchanged initial vector \((1,0,0,0)\) proves the exact-enumerator bound. Filtering positive-head words cannot increase the count.

This is the substantive refinement: all previous tables, transitions, and all-nine formulas are imported rather than re-established. Only an output-nine consumes Fibonacci growth budget.

## Sharpness

For every \(k\), use the target
\[
 s_k=[11]\mathbin{+\!\!+}[9]^k\mathbin{+\!\!+}[11].
\]
It has exactly \(k\) nines. The prior theorem `first_eleven_eq_nine` identifies the state after the leading \(11\) with the state after a leading \(9\). The prior theorem `nines_exact` then gives \(V=F_{k+1}\) before the final \(11\), which swaps \(V\) into the accepting aggregate \(U\). The prior theorem `leading_eleven_positive` says that every inverse half-word has positive first coefficient. Hence canonical filtering discards nothing and
\[
 |\operatorname{canonicalPreimages}(s_k)|=F_{k+1}.
\]
The source does not re-enumerate the all-nine family.

## Actual-word uniqueness

If \(k(s)=0\), the complete preimage list has length at most \(F_1=1\). The existing `mem_preimages_iff_actual` then shows that any two `ActualFiber` witnesses for \(s\) are equal as coefficient half-words. This includes zero-head half-words.

## Relation to P196 and limits

The bound isolates the branching cost of output-nine coefficients in one nongrowing inverse layer. It can make later inverse-history searches sensitive to nine density instead of total width. The sharp family rules out a stronger uniform bound depending only on the number of nines.

The counted objects are **coefficient half-words**, not decimal digit splits or distinct positive integers. The imported semantics cover even mirrored coefficient words and an actual no-overflow condition; no odd-center extension is asserted. The result neither bounds how many nines the orbit of 196 has, excludes a palindrome candidate, nor proves that a chosen inverse chain belongs to the orbit of 196. **P196 remains undecided.**

## Remaining verification

The actual source, full five-endpoint typed audit, definition signature, exact foreign headers, and dependency identities are included. A native Lean compile, endpoint axiom audit, and exact source/object provenance acceptance are still required. The source-check receipt is a structural author check only and does not replace Lean.
