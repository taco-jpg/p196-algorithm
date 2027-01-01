# Odd digit mass as a reverse-add safety criterion

**Status: independently verified conditional criterion, not a proof of decimal Lychrel existence.**

The original `DecimalMass.palindrome_step_digitSum_all` theorem gives the two necessary scalar alternatives for any palindromic output of one actual decimal reverse-and-add: the output digit sum is twice the input digit sum, or eleven times the output digit sum equals four times the input digit sum. Consequently every actual palindromic output has even digit sum (and the exceptional alternative has digit sum divisible by four).

This checkpoint provides the exact parity corollary, its equivalent odd outgoing-carry-count condition using the original mass balance, and a conditional all-time extraction theorem. An orbit with odd digit sum at every positive age would yield a decimal Lychrel seed at its first output. No such orbit is constructed here.

- Source: `OddDigitMass.lean`
- Dependency: `P196.Foundations.LychrelDigitSums`, original reverse-and-add and digit sums unchanged.
- Independent strict Lean 4.19.0 and official kernel replay: six named endpoints pass; only standard axioms.
- This is not a claim of novelty for the foundational scalar alternatives or an all-time invariant.
