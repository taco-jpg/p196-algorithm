# P196 — finite nonpalindrome certificate for affine RLE phase cycles

**Status (2026-12-29):** mathematical conditional theorem; **not a kernel-verified Lean module**, not an instantiated decimal cycle, and not a proof that 196 (or another number) is Lychrel. This note deliberately adds no new physical Step, safety, drift, or actual-entry assertion.

## Hypotheses / original reconstruction boundary

For each phase p of a finite-period *conditional* expanding template, let the actual canonical decimal reconstruction be the finite digit word
`W_p(k) = d[p,1]^(a[p,1]+k*b[p,1]) ... d[p,m]^(a[p,m]+k*b[p,m])`, for all natural k.

Require:
1. This is **exactly** the digit word of the corresponding original numeric state, not merely a folded coefficient word, projected carry trace, or virtual profile. The original center, terminal extra digit, carries, and both caps are already reconstructed into this word.
2. Digits lie in 0..9; the first digit is nonzero, except the conventional zero representation. Every run length is positive for all k >= 0 (e.g., a_i >= 1 and b_i >= 0 when lengths are natural affine gains).
3. Adjacent run labels differ: the displayed RLE is *maximal*. If caps/centers create equal neighboring labels, merge their lengths before applying the criterion. If a run vanishes, stratify at its finite vanishing threshold and normalize each regime separately.
4. The finite template's phase set includes all temporal Step states, not just return phases.

## Exact theorem

For a fixed phase, W_p(k) is a decimal palindrome iff for every i in 1..m:
- d[p,i] = d[p,m+1-i], and
- (a[p,i] - a[p,m+1-i]) + k*(b[p,i] - b[p,m+1-i]) = 0.

**Proof:** The maximal RLE of reverse(W) is the reversed list of maximal RLE pairs, with every run's digit label and length unchanged. Uniqueness of maximal RLE proves both implications. Decimal palindrome means literal equality to the reversal of the **canonical** decimal digit word, so no reversal of zero-padded numeric strings is substituted.

### Exact finite all-k algorithm

For each phase:
- If mirrored labels differ at any pair, **PASS** for every k.
- Otherwise form the finitely many integer linear equations A_i + k B_i = 0. If any B_i = 0 and A_i != 0, **PASS**.
- If every B_i = 0 and every A_i = 0, **FAIL**: all k are palindromes.
- Otherwise choose any B_j != 0. Any palindrome requires k = -A_j/B_j. If this quotient is not a nonnegative integer, **PASS**. If it is, evaluate *all* remaining equations at this single k. If all hold, **FAIL** with the exact bad iteration; otherwise **PASS**.

The cycle passes universal palindrome avoidance iff every phase passes. The procedure is complete under the hypotheses, requiring O(sum_p m_p) arithmetic operations (with normal integer-operation complexity), and does not require an infinite run or numeric expansion.

## Fixed mirrored-digit boundary witness (simpler sufficient certificate)

It suffices, at each phase, to exhibit a fixed 0-based offset r from both ends at which the exact reconstructed digits differ for all k. When the selected left and right run identities are constant, check their membership by inequalities of affine prefix/suffix lengths. Each affine inequality E(k) >= 0 for all k >= 0 is equivalent to E(0) >= 0 and slope(E) >= 0. Check the two chosen digit labels are unequal. This can be smaller than full RLE vector comparison.

A strict inequality may be expressed as E(k) >= 1. If index r(k) is itself affine, the same intercept-and-slope test applies. Care is needed to use the *same* mirrored offset from the two ends and the canonical full width, including center/terminal extras.

## Numeric controls (literal digit words, not physical return cycles)

1. `1^(k+1) 2^3 1^(2k+2)`: always nonpalindromic for natural k, despite symmetric label sequence (difference between exterior lengths is k+1). This illustrates why label-only testing is not complete.
2. `1^(k+1) 2^3 1^3`: palindrome exactly at k=2, so checking k=0 alone is unsound.
3. `1 2^(k+1) 3`: never palindromic because the two terminal labels differ.

Each is canonical, maximal and has strictly positive run lengths. None is asserted to occur in reverse-and-add dynamics.

## Link to a conditional expanding machine

Assume separately a genuine original-Step template theorem supplies all phase states for all k >= 0, including correct carries, center, terminal extras and physical entry. If **each** phase's reconstructed canonical word satisfies the finite test above, then all Step states in that template are nonpalindromic. Coupled with a certified actual entry, this yields a genuine infinite palindrome-avoiding original orbit from that entry. Without such an instantiated cycle and entry, no decimal Lychrel existence result follows.

This checks **literal palindrome absence**, rather than relying on a surrogate `NumericBad`. To infer absence of a project-specific `NumericBad` predicate, an additional established equivalence between that predicate and palindrome detection on the exact reconstructed words is required; it is not assumed here.

## Non-overlap and verification

- #610: original physical arithmetic, phase reconstruction, conditional cycle and actual entry.
- #625: RLE normalization and exact whole-word semantics.
- #210: guard recurrence / self-cover, not palindrome avoidance.
- #213 and #216: separate bad-grid and finite-depth rejection machinery.

The proof above is mathematical only. The cited #610 SHA `fd0f9d4403bd5aa342bc0c0fb6bf4c21398e26e5` could not be fetched as a GitHub commit in this session, so no assertion is made about its Lean signature or successful integration. **No Lean 4.19.0 kernel replay has occurred for this note.** Future formalization must first prove the original numeric reconstruction ↔ maximal digit RLE equivalence and then the reverse-RLE uniqueness lemma; no `sorry`, `admit`, or `native_decide` is authorized.
