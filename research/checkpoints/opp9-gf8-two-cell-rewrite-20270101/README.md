# Exact two-cell moving rewrite GF8 closure

2027-01-01 Pacific. Paper reduction + executed C++17 exhaustive finite-state closure, not Lean kernel verification and not a decimal Lychrel existence proof. Read the original opp9-stack-head-budget-20261231 README/recovery.py and the one-cell rewrite checkpoint. Recent Opp9 commits include becebabe24e4d04cfc668c6074d8b7a5405d1c5d (CBB) and 999de7d7921b3b6614eb3fde97d0cd545d4c9a64 (GFFFF GF). This continuation addresses the previously timed-out two-cell nonlinear rewrite rather than duplicating local stack learning.

Let W=(GF)^4. At every boundary write the ordinary folded word as w s, with w nonempty and s exactly two coefficients; require W(w s,c)=(w a b s',c'), where s' is again two coefficients, with true center c'. The two appended coefficients are newly protected, and the two writable coefficients may both change arbitrarily. No upper bound on |w|.

Use the exact temporal port determinization of ../opp9-gf8-one-cell-rewrite-20270101/README.md: each of eight clocks has ascending carry l, outgoing descending carry h, and preceding high emitted digit d (only on growth). At a spatial column x, choose descending inlet H, impose floor((x+H)/10)=h, pass floor((x+l)/10), H, and (x+H) mod 10 on G. The emitted folded coefficient is (x+l) mod 10 plus d on G, or plus (x+H) mod 10 on F. Retain a path iff its coefficient after all eight clocks equals the input. The root enforces true growth/flat calendar and positive first coefficient. The deterministic subset D(w) represents exactly the attainable temporal port tuples after reading the preserved prefix w, by induction on its length. All intermediate rows contain w because actual digit length never decreases. A separate executed check found zero incoming transitions to either root port or root subset, so the root's special positive first-letter restriction cannot accidentally apply to an interior column.

For each such tuple, terminal processing of s uses actual ascending carries over the current suffix, true even terminal high carry equal to final ascending carry or true odd center normalization, and descending traversal back to the cut. Reject unless its outgoing high carry agrees with the tuple. Apply the exact growth shift and true middle update on every clock. Thus an accepting suffix path is equivalent to genuine original decimal W on that prefix class. Its output is unique for each (D(w),s,c), independently checked across duplicate acceptances. Append a,b using the same deterministic transitions, keeping only the final two writable coefficients and actual center. The edge target must itself accept a W macro. Every physical macro chain yields a class chain; each edge acts on every representative of its source. This is an all-width quotient, not a bounded cap enumeration.

## Acceleration and complete closure

The former implementation repeatedly processed every suffix against every full port tuple. Build a trie over chronological 6-bit temporal port letters instead. At each trie node retain initial suffix labels and their current suffix+true-center states. Pass exactly those for which the next local terminal step is legal to each child, reusing the common temporal prefix. Induction on trie depth proves the leaf records equal the naive full-tuple audit. The initial pool comprises all 19^2*11 possible two-letter tails and actual centers (even or one of ten digits). No port pruning except exact failed carry tests.

Executed g++ -O3 -std=c++17 rewrite2.cpp -o rewrite2 && ./rewrite2:

    PORTS 244785
    SUBSETS 20886
    TRIE 715612
    ACCEPTING PORT TAILS 4040381
    VALID 4052029
    EDGES 25801
    MAX EDGES 2

The functional directed graph has no cycles, and longest edge path two (three accepting macros). Therefore **four consecutive W returns preserving the protected prefix with two writable terminal coefficients are impossible**, for every finite initial width, even allowing arbitrary suffix and center changes. This is sharp, and two writable cells do not improve the maximum over the one-cell variant.

## Sharp genuine seed

n=96965500208. Initial q=(17,6,11,6,5), center digit 5. Independently replayed integer n+int(reverse(str(n))), checking true growth on each even-index transition and no palindrome on all 25 rows.

    clock decimal integer            folded prefix and suffix                       center
    0     96965500208                17,6,11 | 6,5                                 5
    8     935156565651638            17,6,11,2,10 | 12,10                          6
    16    9351588534358851638        17,6,11,2,10,16,16 | 10,6                     4
    24    93515884317770248851638    17,6,11,2,10,16,16,8,5 | 1,14                7

The protected prefix grows by six ordinary pairs without depletion, with both terminal cells genuinely changing. Actual width 11->15->19->23.

Remaining gate: a wider or nonmonotone rewrite window or a genuinely variable calendar. This result does not exclude these, or the general GF orbit. No Lean executable available; no claim of kernel verification. No Work or Codex, no changes to original definitions.
