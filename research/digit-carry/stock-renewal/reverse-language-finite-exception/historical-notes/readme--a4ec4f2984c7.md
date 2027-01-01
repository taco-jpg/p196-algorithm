# Finite-exception reverse-language exploration (2026-12-31 Pacific)

**PAPER ARGUMENT / COMPUTED ONLY. No Lychrel witness, no Lean replay, no accepted all-time certificate.** The original definitions in P196.Foundations.LychrelDigitSums and the physical FoldedCarryTransducer remain unchanged.

Criterion: an unbounded set S of positive nonpalindromic integers with the property that every x in S above B has an original predecessor y in S (step y = x) implies an IsLychrel root r in S with r <= B. Strict numeric decrease backwards reaches a bounded root. If all those finitely many roots hit a palindrome, their safe initial segments form a finite union, contradicting unbounded S. This extends the reverse-cover idea to same-width predecessor edges as well; no concrete S is asserted.

Use admissible complete folded coefficient words q, with the original true even/odd terminal and BadWord safety test. V(q) is the positional value of the full symmetric coefficient sequence. Exact physical folded transducer q -> q' implies V(q') = step(V(q)). For a safe admissible regular base language L0, iterate L_(i+1) = L0 ∩ Image(L_i), including both growth branches, actual carry gates and terminal emissions. If L_i is unbounded in pair width and L_i minus L_(i+1) is finite, the criterion applies; a live-acyclic difference product bounds the exceptional width. No fixed growth calendar, fixed period or fixed witness is required.

Exploratory computations:
- Global safe DFA 5 states -> 644 after one image; difference infinite; second image exceeded 250,000 deterministic subsets.
- Period-three body rotations of [3,3,18], [12,6,12], [5,14,5], [11,8,11], minimum 12 pairs, arbitrary head/tail collars of width k: empty language for k=0,1,2,3,4 after 2,3,6,7,10 images respectively. k=5,6 exceeded 50,000-subset cap.
- Scalar 6/12, minimum eight pairs, matched real center, no tail collar: k=1..5 arbitrary exterior head caps empty after 2,4,7,12,13 images; k=6..8 hit cap.
- Scalar six-cycle 2,4,8,16,14,10: same head caps k=1..5 empty after 2,4,9,11,14 images; k=6..8 hit cap.
- Unlimited count of 6/12 runs, minrun 2 or 4, bounded arbitrary gaps, matched real center: all eight tested configurations empty after 7–13 images, largest head=5/gap=1/minrun=4.
- NFA iteration via trim + strong bisimulation bypasses subset explosion temporarily: head=6 scalar6 retains unbounded language through 3 iterations, 10,236 reduced states, next raw NFA exceeds 80,000; scalar2 and multirun retain 2 iterations then hit cap. Difference tests above subset cap unknown.
- Random scalar-tail canonical-head search: 100,000 trials, head cutoff 100, time cutoff 2,000, both scalar cycles and both parities; no cycle. Longest sampled run before cutoff 217 clocks.
- Independent small-word ordinary-integer safety, folded update and successor arithmetic checks passed 3,969 complete inputs; restricted NFA/DFA image equivalence checked for 3 small iterations. An initial validation harness compared folded digits with the wrong time index; corrected harness passed, search implementation unchanged.

The scripts, JSON, logs and uncompiled conditional Lean adapter were saved in a separate downloadable checkpoint archive in the research chat. This repository note is a summary, not a source-bound receipt or an accepted proof. No active Lean source changed. All cap failures are unknown, not exclusions. No fixed-width result is generalized to arbitrary widths.

Next: replace brute subset scans with a phase-aware symbolic quotient and a regular grammar allowing variable-width exterior regeneration; accept only a verified unbounded language with finite reverse-image difference. Serotine registration was refused due to agent capacity, so no workspace message was posted. No ongoing execution or later delivery is promised.
