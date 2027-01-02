# Repeated anti four-block genealogy

Let s≥1 and U_s=(10^(4s)−1)/101. A true even folded source in the paired-extreme language X_s is specified by starting with ordinary symbol 18 and state H, then using the following two-state tiles until the total ordinary length is 2s−1:

| state change | appended raw ordinary cells |
| --- | --- |
| H→L | 18,0 |
| L→H | 0,18 |
| H→H | 18,9,9,18 |
| L→L | 0,9,9,0 |

Both endpoints are allowed, true center absent. Equivalently this is the exact Fibonacci-count source language (1,2,3,5,... by s) of two consecutive genuine growths into the even folded word consisting of the first 2s cells of the period [10,8,8,10]. The intermediate odd word is the first 2s−1 cells of period [9,18,9,0], with doubled center 18 for odd s, 0 for even s. The third original reverse-add numeral is exactly 110U_s. This is genuine for every tile path, not just the all-extreme source.

The all-extreme X_s path is the literal palindrome U_s. Its first three next numerals are 2U_s, 11U_s, 110U_s, from the exact repeated decimal blocks 0198 and 1089 (with the initial leading zero removed in 2U_s). All three outputs are nonpalindromic. Other X_s paths permit nonpalindromic source numerals and have the same folded second image and the same third actual numeral.

## Exact prior-growth classification

The checker uses ordinary real low/high carry bits, the growth delay digit, true initial ports, true odd/even terminal and the extra ordinary cell at odd→even growth. The finite graph products are all-width; DFA acceptance is the sole target-word/center constraint, never a bounded-width sample. Each row below gives the minimized DFA state count for a preceding G F^r epoch, r=0,1,2,3,4. The one-state readers have no accepted terminal state.

| target language | preceding epoch reader counts |
| --- | --- |
| A = repeated [10,8,8,10] even | 5,1,1,1,1 |
| unique odd G predecessor of A | 9,1,1,1,1 |
| X_s | 1,10,1,1,1 |
| sole GF predecessor language of X_s, ignoring safety | 1,1,1,1,1 |

The only third-layer epoch is GF, but imposing original non-Bad masks makes its entire 37-state NFA coaccessibility set empty. The fourth-layer exclusion does not impose safety. This is a rooted obstruction for these precise languages, not for other post-release shapes.

The numerical common target 110U_s has decimal digits 1 followed by (0891)^(s−1) and 0890. Any F representative of its raw column sum has outer low digit 0 and consequently would have q0=0, contradicting a positive head. For a G representative, the outer two normalized digits force q0=10, low-out1/high-in0. Subsequent outer-in pairs uniquely force q1=8 with port00, then q2=8 with port01, q3=10 with port11; the same four-cell pattern repeats, both possible true even midpoint alignments satisfy their terminal carry equality. Thus its raw next-preimage is exactly the A family (not merely a numerical factor coincidence).

## Replay and scope

Exact checker blob `7183f9009f0590d6786cf1ce9a11a5a53376d37e`; independent root Node replay verified the SHA, all four exact layer counts, mandatory unsafe third layer and 609 literal X_s paths for s=1..13, all three original outputs nonpalindromic and endpoint 110U_s. Execute `node check.js`. The graph result is computational, not a claimed Lean theorem. With the original bound of at most four flat steps between growths, no late recurrence or bounded-root arbitrary-depth ancestry of this precise pure family is possible. Other same-future targets after its genuine scalar/zero contact are not excluded. **No decimal Lychrel existence theorem follows from this finite relay.**
