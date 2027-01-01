# Bounded-root co-Büchi existence criterion

**Status: independently verified conditional reduction. No bounded-root selector, actual seed, or decimal Lychrel existence theorem has been established.**

Define `palCount n H` to count actual decimal palindromes in the first H values (including time zero) of the original numeric reverse-and-add orbit.

* If decimal Lychrel existence is denied, every actual value has a later palindrome, so the palindrome count is unbounded on every orbit.
* For a finite bound B on possible numeric roots, this unboundedness can be uniformized: for every C, a common finite horizon forces more than C palindrome visits for every n≤B.
* Thus fixed B,C and actual prefixes of arbitrary horizon H from some n≤B, each with palindrome count≤C, imply original `DecimalLychrelExistence`.
* Equivalently, a bounded-root inverse selector may pass at most a uniform C genuine palindromes before reaching arbitrarily long genuine safe intervals. Safe ancestry is not necessary.

## Evidence

* Exact source Git blob `8860e0924cb7da74a911b45672269825f414de6f` (`BoundedRootCoBuchi.lean`).
* Imports only the original `P196.Foundations.LychrelDigitSums`.
* Independent replay: Lean 4.19.0 strict warnings-as-errors and official lean4checker PASS all eight endpoints, standard axioms only `propext`, `Classical.choice`, and `Quot.sound` as applicable.
* No `sorry`, `admit`, or `native_decide`.

The uniform root bound and uniform palindrome budget are hypotheses, not established consequences of the known timer families. Arbitrarily long safe intervals alone, even from the same seed, do not imply the result.
