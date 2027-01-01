# StrictGF moving-prefix subset renewal (2026-12-31 Pacific / 2027-01-01 UTC)

Status: **exact finite-state computation and paper proof; no decimal Lychrel witness, no Lean kernel verification**. The original `reverse10`, `step`, `orbit`, `IsLychrel`, and `DecimalLychrelExistence` in `lean/P196/Foundations/LychrelDigitSums.lean` are unchanged. This checkpoint uses the strictGF physical head cycle from the prior strictgf-cofinal-reverse-cover checkpoint. Latest reviewed commits include c012cf433fbbfd531180c4ef7dd744d4928d3662, 89eca8c63f46e39c2b8eed3efc0ec2faeea0cfa2, 203c82df054c1243b5074ca02dcedaff8708bb53 and 583e761b1e21eea71094ad15c61f3540f392d8bd. Public literature continues to describe the decimal existence question as open (https://mathworld.wolfram.com/LychrelNumber.html; https://accromath.uqam.ca/2026/02/quand-les-nombres-se-refletent-le-palindrome-introuvable/).

## 1. Exact constructive architecture

Let C be eight consecutive ordinary reverse-and-add clocks with real growth pattern GFGFGFGF, starting at even decimal width. Fold each row into outside-in pair sums and retain its optional true middle digit separately. The known head cycle, indexed by phase 0..7, is
```
17,5,0 ; 8,13,5 ; 17,6,11 ; 8,14,8 ;
17,8,17 ; 8,16,16 ; 17,13,14 ; 8,12,9.
```
Start at any even phase. Each G has outer coefficient 17, so the output has first digit 1 and last digit 7. Each F has a coefficient >9 in its first three pairs; in a nongrowing step any nonzero carry implies an unequal reflected digit pair. For the latter statement, if all output digits matched under reflection, the original symmetric raw column sums imply that incoming carry differences equal ten times outgoing carry differences; both differences are bits, hence zero. At both ends the carry is zero; the resulting two-periodic carry relation and the zero end conditions force all carries zero, a contradiction. Thus all eight outputs are nonpalindromic. In fact the initial first pair 17 is odd and already proves the source nonpalindromic.

Consider any arbitrary-length physical prefix P of at least three pairs. A state is a true even row P u, with a terminal cap word u of length k. Require the exact C output to be P v, retaining the same ordered source prefix, with |v|=k+2 (four actual digit-growth steps). The next cut may advance by k+2-k' pairs, leaving a new cap of length k'. This can change every macro and is not restricted to a fixed cap shape or stock length.

The key is to track the **entire subset of possible eight-layer cut-port tuples for a given P**, not one chosen tuple. A single-port carry trajectory could be incompatible with the next macro even when another trajectory on the same P works. The full subset removes this spurious restriction and permits arbitrary actual changes of intermediate prefix digits and carries between macros.

## 2. Exact graph and finite seed criterion

For a clock g in {0,1}, pack low carry l, outgoing high carry h and pending high digit d as 20*l+10*h+d; on F d=0 is a sentinel, on G d is real. For an ordinary pair q, enumerate the inward high carry b in {0,1} with floor((q+b)/10)=h. Emit the pair
```
(q+l)%10 + (g ? d : (q+b)%10)
```
and update the port to
```
20*floor((q+l)/10)+10*b+(g ? (q+b)%10 : 0).
```
For all eight layers synchronize adjacent emitted/input coefficients on each ordinary column; the initial ports are 11 for G and 0 for F. Impose the first-three-pair head cycle and equality of the final emitted coefficient with the initial coefficient on every column of P. The subset construction starts after those three prescribed input pairs; a transition on x takes the union of all synchronized outgoing tuples whose source and final coefficient both equal x. Every subset reached by finite BFS has at least one concrete prefix representative. By induction on the prefix length, it contains exactly the cut tuples supported by that prefix, with precisely the stated equality constraints. There is no cutoff on prefix length.

For a cap u, process its ordinary columns through the eight-layer system without enforcing source/output equality. At the actual terminal, use even l=h; on G from even width take the pending digit as the genuine new middle. For an odd input middle digit c, normalize 2c+l, check the outgoing carry h, and retain the normalized digit on F or append its sum with the pending digit on G. Newborn pairs are physically processed by subsequent layers. After eight clocks the result is again even, with exactly two additional folded pairs. Thus the complete compatible output tail v is determined by the subset and u. A real finite P u has one deterministic physical output, so all completions, if any, have the same v.

For each reachable subset S and cap u of length at most K, retain the vertex (S,u) exactly when a genuine completion exists. For each k'<=K with 0<=k'<=|v|, split v=a u' with |u'|=k', and use the deterministic subset transition on a to obtain S'. Retain the edge (S,u)->(S',u') only if the target vertex is also valid. Every edge increases the actual width by exactly four digits and extends or retains the source prefix; the next subset automatically includes **all** possible actual prefix histories. No independent tail carry assumption is made.

If any directed cycle exists, take a reachable concrete prefix representative P of its starting subset, append the indicated cap, and realize the pair word as an ordinary positive integer by splitting each q into min(q,9) and q-min(q,9). The true eight-clock result has precisely the expected folded prefix and tail. Iterating along the cycle extends the physical prefix, retains the real center conditions, and preserves the eight-clock nonpalindromicity proof at every ordinary clock. This would prove original DecimalLychrelExistence using a single finite seed. Even a nonperiodic infinite walk in this finite graph contains a cycle. Conversely an infinite actual orbit satisfying the stated prefix preservation and bounded-cap architecture induces an infinite graph walk. Therefore sink deletion is exact for this architecture, not a bounded numeric scan.

## 3. Completed exact mixed cap search, K=1

The source code uses 48-bit tuples (8 ports, 6 bits each) and exact sorted sets, not probabilistic fingerprints. All four even start phases were searched to exhaustion. The million-subset resource guard was never reached.

| Phase | Reachable subsets | Equality links | Max subset size | Valid cap 0 | Valid cap 1 | 0->0 | 0->1 | 1->0 | 1->1 | Surviving |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|19984|21326|32|908|18392|0|24|6|85|0|
|2|19991|21332|32|906|18375|0|25|6|88|0|
|4|19991|21332|32|905|18382|0|26|6|87|0|
|6|19987|21328|32|904|18394|0|24|6|84|0|

Total 79,953 subsets; 77,166 valid cap vertices. Every vertex is eliminated even with arbitrary alternation of zero- and one-pair caps. This is a complete all-prefix-width obstruction to the specified eight-clock moving-cut architecture with K=1, not to arbitrary strictGF orbits, wider caps, moving left cuts, different macro times, or general decimal existence. Earlier exploratory single-tuple searches (234,300 reachable equality tuples per phase) missed valid compatibility edges, so their negative results are superseded by this stronger determinization. A two-cap single-tuple exploratory run timed out and is not evidence of exclusion.

## 4. Independent actual integer regression

For each phase, reconstruct one concrete representative per determinized subset via BFS. For every cap of length zero or one (all 20 possibilities), perform actual decimal integer digit addition with the reversed numeral, independently of the port recurrence. Check all eight true widths, head rows, equality of the complete old prefix, output tail, and nonpalindromicity on accepted paths; compare both accepted and rejected membership to the graph's terminal completion. This tests 1,599,060 representative/cap combinations, all consistent, with max input width 286 digits. Exactly 77,166 accepted and 1,521,894 rejected. Representative testing is a regression control; the subset induction above is the unbounded-width argument.

The original executed sources are preserved byte-for-byte:
- mixed_subset.cpp: commit cfe973409f0cd6e901b62edcbeb74930033bf838, blob c6f3549882c58d86ae85ee355818e5b38a647944, 4404 bytes.
- numeric_control.cpp: commit 96af926b8783b1ae6ae81c1bc6ec15a297c06294, blob 8a8cea00710be09851388594229f0a9f44d28d63, 2569 bytes.
Both blob IDs matched local executed source and full GitHub readback. Compile with g++ -O3 -std=c++17 mixed_subset.cpp -o mixed; g++ -O3 -std=c++17 numeric_control.cpp -o control. Run each at phases 0,2,4,6. The control compilation emits a harmless warning for the renamed unused original main (implicit return is special to main); that function is not called.

## 5. Decisive next target

The full subset construction is a constructive finite certificate for arbitrary finite caps and moving cuts, stronger than demanding a stationary synchronized carry trace. For wider caps use direct integer execution on one concrete prefix representative per subset to evaluate each terminal word: the proven subset equivalence guarantees the same accepted output tail for any prefix with that subset. This avoids enumerating a product of all possible interior histories for every cap. Search for a directed cycle, or generalize to a finite transducer for a changing suffix with two independent lengths. A genuine cycle must be decoded as a finite seed with all-time closure, not merely sampled. No such cycle is supplied by the completed K=1 computation.

Lean/lake unavailable in local environment. The results are exact finite arithmetic plus a paper proof of correspondence, not Lean 4.19 kernel accepted. Serotine authenticated but new registration was rejected with AGENT_LIMIT; no existing agent displaced or private message posted. No original source or definitions were modified.
