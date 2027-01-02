# Sharp obstruction to whole-prefix nesting over eight genuine GF clocks

2027-01-01 Pacific. Paper reduction and executed exact finite-state arithmetic. **Not Lean-kernel verified; not a decimal Lychrel existence proof.** Read the original opp9-stack-head-budget README/recovery.py, the preceding moving GF interface checkpoint, the asymmetric CBB work, and recent strict-GF reduced-ray and packet-flux commits. This is a nonlinear changing-port extension criterion, not local stack learning or finite cap enumeration.

## 1. The exact target

Let a physical folded row consist of ordinary pair sums w in {0,...,18}*, with w nonempty and w[0]>0, and true center c absent or an even raw coefficient in {0,2,...,18}. Call a return a genuine W=(GF)^4 of eight physical clocks whose entire ordinary output is w a b, i.e. the original w is unchanged and the two new ordinary pairs are appended at the center-facing end. Four genuine G clocks add four decimal digits, so parity returns and exactly two ordinary pairs are added. The new center may differ. Neither the terminal nor the intermediate port traces nor the new pair values are assumed constant. This scope includes arbitrary spatial lengths, arbitrary initial stocks, a changing appended pair, and any compatible autonomous head.

**Theorem (computer-assisted paper argument).** No such physical row can have three consecutive W returns. Two consecutive returns are possible. Thus this particular nonlinear monotone prefix nesting cannot produce a nondepleting all-time stock. This does NOT exclude arbitrary strict GF, a changing old prefix, a moving/replaced packet, or non-GF calendars.

## 2. Complete spatial transducer

For each of the eight clocks the port at a cut is (l,h,d), with l the low-side incoming carry, h the high-side outgoing carry, and d the preceding high emitted digit on G (zero on F). The genuine root is (0,g,g) for each clock bit g. For an ordinary source coefficient x, the exact possible outputs at that clock are obtained by choosing H in {0,1} and requiring floor((x+H)/10)=h. Put L,a=divmod(x+l,10) and h,b=divmod(x+H,10). The output is a+d on G, a+b on F, and the next port is (L,H,b on G or 0 on F). Because no clock decreases width, every retained ordinary source column exists at all eight clocks. Composition through the eight clock slots computes the final coefficient z and the next eight-port tuple. Retain exactly edges with z=x, labelled x. At the initial root require x>0; at all other columns allow all 19 values. The computed root has no incoming retained edge, so this special initial restriction does not exclude any subsequent zero. Each local choice is exhaustive.

This graph has 244785 reachable port tuples and 263584 directed unlabelled edges. Its nondeterminism matters: two different paths with identical coefficient labels can have different temporal carry states. A single repeated-port path would miss physical second returns, so we determinize the labelled graph. For every finite word w let D(w) be the set of all reached port tuples. D(empty) is the singleton root; D(wa) is the union of all a-labelled successors of states in D(w). There are exactly 20886 reachable nonempty subsets, 22276 letter edges, and maximum subset size 32. Closure runs to exhaustion, not to a prefix length bound. Induction on word length proves that every possible path and every attainable subset is represented.

## 3. True terminal and nonlinear append map

For each tuple in D(w), process the actual remaining suffix, initially empty, with actual center c. At clock t start the low computation with l_t and process that suffix. If even, the terminal high inlet is the resulting low carry. If odd, divmod(c+lowcarry,10) determines terminal high inlet and actual middle output digit v. Traverse the suffix in reverse to obtain the outgoing high carry and high digits; reject unless that outgoing bit agrees with h_t. Flat outputs ordinary sums and retains even parity or middle raw 2v. Growth uses d_t as the pending high digit: for an even source its new actual middle raw value is twice the last high digit (d_t when suffix empty), and for an odd source append the new ordinary pair v+last-high and remove the middle. This is the physical center, not an arbitrary cyclic terminal. After all eight clocks, an accepted terminal supplies exactly two extra pairs a,b and a new center c'.

An accepting spatial path plus this terminal has a real canonical decimal realization: split each ordinary q into high min(q,9) and low q-high, and use c/2 as the odd middle. The leading digit is positive. The carry equations, including the actual terminal, reconstruct the unique original decimal addition at each clock. Conversely, a real physical W return gives such an accepting path by taking its actual carries. Thus for each nonempty reachable subset D and center c an accepting state is necessary and sufficient, and the resulting append (a,b,c') is determined uniquely. The code additionally checks that no two port tuples in a subset accept the same center. This exactness is stronger than an existential class relation that could splice incompatible words: every word giving D has the same full terminal behavior.

The macro transition on a valid pair (D,c) is to (D(wab),c'), obtained by two deterministic letter transitions. Keep it as an edge only if the target pair is itself valid for another W return. There are 10980 valid classes, exactly 35 next-return edges, and the set of their sources is disjoint from their targets. Therefore two consecutive such edges are impossible. Three consecutive physical returns would require two consecutive such edges: contradiction. Every actual finite word of arbitrary width was covered by determinization, including all changes in temporal carry states between macros.

## 4. Sharp positive finite witness

Original decimal seed 84799 (ordinary pairs 17,13 and actual middle digit 7) gives the following exact nested returns:

    t=0   84799          q=(17,13)              c=14
    t=8   977293768      q=(17,13,14,5)         c=18
    t=16  9772534363768  q=(17,13,14,5,11,6)    c=8

All 16 individual original reverse-add steps have the exact calendar W W; all 17 rows are nonpalindromic. The two appended pairs differ, and the middle changes; the construction genuinely uses nonlinear terminal evolution. It saturates the theorem, and cannot be iterated a third time as a whole-prefix nesting.

## 5. Reproduction, scope, and next gate

Run python certificate.py (Python 3.8+, standard library only). Executed locally:

    PORTS 244785 263584
    SUBSETS 20886 22276 32
    PHYSICAL CLASSES 10980 NEXT RETURN EDGES 35
    SHARP [((17, 13), 14, 84799), ((17, 13, 14, 5), 18, 977293768), ((17, 13, 14, 5, 11, 6), 8, 9772534363768)]

The original recovery and head-budget scope is unchanged. This eliminates the entire append-only GF8 invariant even with changing temporal ports and arbitrary nonperiodic spatial material. A productive next route must allow real rewriting of previously retained ordinary columns (for example, a bounded moving rewrite window coupled to a changing terminal) or a variable calendar, not simply extend a stationary prefix. No Lean executable in this session, no sorry/admit/native_decide, no Work or Codex. No all-time existence claim.
