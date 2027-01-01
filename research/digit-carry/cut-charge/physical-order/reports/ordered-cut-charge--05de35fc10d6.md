# Ordered physical cut-charge refinement

**Status: exploratory only. Decimal Lychrel existence remains unproved; no Lean theorem is claimed.** The code is a small overlay of native #965's corrected full-port engine, source blob `1b1229be6fcc107e6f6bda2488fc42c46c7221f1`; the carry and centre maps are unchanged.

## Exact tags and closure criterion

Let the actual halfwidth be m, q_i the outer-to-inner sum of the two reflected digits, and c either null (even width) or twice the centre digit (odd width). Define H_0=0, H_(i+1)=10 H_i+q_i (mod M), and J_i=i (mod P). Use M a multiple of 99. The new cut tag is (H_i,J_i), not an unordered digit sum. The existing two physical carries and the growth-port previous high digit remain intact. The graph simultaneously computes both source and target tags using the actual local output q'_i, not an assumption about samples.

After the first even-width source, every original iterate is divisible by 11: for even length reversal negates the residue, and for odd length it preserves the residue. For an odd current width 2m+1 and true centre digit d=c/2, n mod 11 equals the alternating reflected digit sum plus (-1)^m d. Therefore H_m=d (mod 11). This is an exact terminal constraint for the literal seed at the minimum halfwidth 20. It does not impose a spurious constraint on even widths.

At a growth step an odd source creates one new folded pair; an even source does not. The target tag must advance by that real extra pair at the true terminal, not by a padding symbol. The scripts preserve this distinction. No new arithmetic map is introduced.

The history refinement additionally attaches the **previous row's** tag at the same outer cut. Every true row has halfwidth equal to its predecessor's or greater by one, so this history tag is defined at each current pair. For the new pair created at an odd growth step, its history tag is the source's true terminal tag. The target terminal also stores the entire source's terminal tag, even when one new pair is created. A previous-prefix charge sequence is powerful: adjacent residues determine the preceding row's q_i uniquely, since q_i is in 0..18 and M>18. The separate width residue tells whether there was a newborn pair. The present implementation retains these tags but does not yet run a separate predecessor-membership checker.

For fixed M,P,k the labels and categories form a finite alphabet (including the finite history tag). The operation unions every live exact-transducer output factor into the corresponding category. Ignoring implementation limits, this is monotone on a finite powerset lattice and hence must eventually stabilize or encounter Bad. This is a convergence proof for the abstraction, **not** a proof that the eventual fixed point excludes Bad. A valid positive certificate requires all of: original seed prefix and category inclusion; exhaustive exact image inclusion for both possible next-growth bits with true terminal ledger; no live Bad path; and checked Lean soundness and induction. No such certificate has been produced.

## Bad exclusion is about physical palindromes

For a flat addition, equality of the normalized low and high digits at each reflected position forces equality of the incoming carries and of the outgoing carries, since carries are binary. Starting at the real exterior, both are zero, so all q_i<=9, and an odd centre must have c<=9. Conversely that condition produces a palindrome.

For growth, the new leading digit is 1. Matching it to the old lowmost output forces q_0=11. Inductively, if the preceding coefficient is 0 or 11, the low digit at the next cut must equal the previous high digit. The two binary carry equations then force the current coefficient to be 0 or 11 as well. At an odd source terminal, equality at the newborn pair forces c=0 (the only even member of {0,11}). An even source has no newborn pair. Conversely these conditions with real carries produce a palindrome. The witness extractor independently constructs a positive integer from the folded word and checks its actual reverse-and-add result for palindrome.

## Reproduction and results

Use a checkout containing the pinned blob. Node scripts:
```sh
node research/checkpoints/ordered-cut-charge/ordered-tag-overlay.js - 99 1 3 40
node research/checkpoints/ordered-cut-charge/ordered-tag-overlay.js - 99 2 3 100
node research/checkpoints/ordered-cut-charge/history-refinement.js 120 99 2 3
```

All three variants use literal 196, first 300 orbit rows, minimum halfwidth 20, k=3, and per-graph cap 200000. All 216 eligible literal source paths were independently audited: exact input labels, every edge's actual output labels, and terminal, including the new pair. The direct first 300 literal states are nonpalindromic in the integer replay.

| Tag | Result | Last observed growth |
|---|---|---|
| H mod99, P=1 | Bad in zero-based round 34 | 539418 factors, +221130 in round 33 |
| H mod99, P=2 | 80 completed Bad-free rounds; graph cap 200001 in round 80 | 1588484 factors, +1041267 in round 79 |
| H mod99, P=2, one-generation history | 120 completed Bad-free rounds; no cap, no fixed point | 321580 factors, +22327 in round 119 |

P=1 physical Bad witness: q=[3,5,2,1,3,6,6,3,6,8,8,9,8,5,1,3,5,9,7,2,3], c=null. Canonical positive realization:
```
352136636889851359723000000000000000000000
+ reverse
=352136636889851359723327953158988636631253
```
This is a ghost admitted by the abstract grammar; no ancestry from 196 is claimed.

**Audit failure caught and repaired:** an early P=2 run incorrectly reported a fixed point after one round because a local map variable M shadowed the modulus M, silently excluding odd terminal rows. Literal-path audit failed at t=86, c=14. It was corrected by naming the modulus MOD. An earlier one-code-unit label encoding also exhausted its code range and was replaced by fixed two-code-unit labels with explicit capacity check. Neither false result is a positive certificate.

Execution was via JavaScript against the exact fetched source. The local environment had no Lean/lake executable; no original Lean kernel verification was possible. Serotine rejected a new registration with AGENT_LIMIT. No new branch was created.

Next mathematically stronger step: store the previous true centre/growth/port ledger and reconstruct the complete previous q word from the history residues. Use the existing exact transducer to require the reconstructed predecessor to belong to the appropriate grammar, including the odd-growth terminal. This is a genuine ancestry intersection, rather than just increasing a modulus or fitting longer samples.

## Exact predecessor intersection (follow-up)

Published `predecessor-intersection.js` at commit `ab392eac21559edf6f2c363745dc4a789579cfc4`. It stores the complete previous base physical port at each cut, rather than just the residue; a real odd-growth newborn column instead stores the predecessor's terminal. Each adjacent history port must have the exact preceding carry and charge state, and its physical output must equal the current folded coefficient. The previous terminal is checked with the original `term` and `end` functions; an extra pair is accepted only as the final newborn column. The previous word must also satisfy the base-factor projection of the current grammar (plus the initial literal short rows).

This is an ancestry intersection, not merely a larger modulus. Its forward soundness at a candidate fixed point follows because the emitted history is the actual current physical row. If the successor's factors belong to the fixed point, its predecessor's factors belong to the base projection since that predecessor is the source row itself. Projection and the abstract image are monotone, so the same finite-lattice convergence argument applies; safety still requires an actual Bad-free fixed point. The base-factor projection is an overapproximation of the projection of the full accepted language, not an exact existential projection of the augmented accepted language.

Reproduce:
```sh
node research/checkpoints/ordered-cut-charge/predecessor-intersection.js 120 99 2 3
```
All 216 literal transition paths audited. With the same original seed, threshold and factor width, 120 rounds completed without a Bad path. Round 119 began with 1026 categories and 244283 factors, added 13754 factors, and had maximum image graph size 1554 (total 244171). This reduces growth relative to the residue-only history grammar but is **not** a fixed point. An attempted 150-round run with an additional 1.5-million-factor guard exceeded the execution time limit and gave no result. No additional round count is certified. No Lean existence result, no claim of an actual Lychrel seed.

Further work should replace the base-factor projection with the exact existential projection of a physical accepted-language automaton, or find an analytical bound/inductive widening that produces an actual closed factor set. The present computation alone cannot justify extrapolation to infinitely many rounds.
