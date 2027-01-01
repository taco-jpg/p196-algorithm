# Physical constant-run insertion renewal, independent of fixed stock labels

2026-12-31 Pacific. **No all-time witness, no new Lean kernel check.** This is a sufficient constructive test for arbitrary numbers of independent stocks, including stocks that merge. It does not require a preassigned growth calendar or a return to the original neutral-relay phase.

Start from the exact A0, B0, reverse B0, terminal14 word of [NeutralSingletonRelay](../centered-stock-relay/README.md), with three independent stock lengths a,b,c >=5. The code includes the actual coefficient literals. A row consists of the exterior-to-center folded coefficient list and either no center or the true doubled middle digit. Each step normalizes the full symmetric raw word, starting with low carry zero, appending the actual overflow, then folds the genuine resulting digit word. All safety tests use both exact original BadWord clauses.

## General run-insertion lemma (arithmetic proof)

Let the base folded word have a maximal constant run q^n, n>=4, at positions s,...,s+n-1. Insert k>=0 copies of q at position s+2. The incoming and outgoing carry bits of that run do not change: the transition on a carry is constant for q<9 or q>9 and the identity for q=9. In the middle of the run, the two low/high digit values are constant. The ordinary output at insertion index s+2 is therefore constant, whether the output uses the same high digit (F) or previous high digit (G): the preceding high digit is already an interior high digit, and the following high carry is fixed by the next constant coefficient. Inserting k extra copies inserts exactly k copies of that output coefficient at the same folded index. The leading carry and actual center calculation are unchanged; the full width increases by 2k, so the center parity is unchanged. For multiple independently extended runs, apply this identity successively, shifting the subsequent run positions as appropriate. Different output runs may merge, in which case their additions sum.

Thus an entire finite macro can be certified uniformly in independently nonnegative insertion counts if every marked run has base length >=4 at each step and the marked descendant is identified exactly. The implementation additionally checks single-copy insertion by direct full physical normalization. That check is a diagnostic of the arithmetic argument, not the reason arbitrary insertion counts are allowed.

## All-time sufficient criterion

Encode each run by its value and its length truncated at 4; include the actual center. Suppose two base rows have the same such skeleton at distinct times. If the later row is componentwise at least as long at every marked run, with every short run unchanged, and the intervening macro:
1. avoids both original BadWord patterns in every base row,
2. transports every marked run to a run of base length >=4 at every step, and
3. ends each marked descendant in a marked run of the original skeleton,

then the upward cone of arbitrary independent additions to the initial marked runs returns into itself. At the final row each marked length is its nondecreasing base return length plus a sum of incoming nonnegative additions. This allows merge of independent stocks and does not require invertibility of the stock map. By induction the macro repeats forever from any member of the cone, with true physical carries and centers. Insertion does not change the set of coefficient values or the leading coefficient, hence preserves the exact base safety test. Taking the first actual integer output of a positive decimal realization of the initial folded row then proves ordinary decimal Lychrel existence by the original BadWord equivalence, without needing the initial realization itself to be nonpalindromic.

A candidate must satisfy these conditions; matching skeletons or monotone concrete lengths alone are not enough. The search stores the first occurrence of each skeleton and tests this sufficient criterion. It does not exhaust all possible recurrence certificates.

## Reproduced neutral-relay search

    g++ -O3 -std=c++17 relay_run_search.cpp -o relay
    ./relay 1500

All 1000 independent triples from {5,6,7,8,10,13,20,35,60,100}^3, each with the actual even terminal14. Exact output:

    roots=1000 steps=1500000 contacts=0 dominates=0 verified=0 bad=0 max=1500

No repeated truncated-run skeleton occurred within the inspected interval, hence no candidate reached the certificate stage. This is a scoped finite negative test of a genuine sufficient renewal criterion, not a conclusion about longer clocks, other stock sizes, variable nonconstant tiles, or the existence question. The direct arithmetic check is not the original Lean checker. A future positive instance should be translated into original CompleteStep/Walk and the standard all-time safety bridge and checked with Lean 4.19.
