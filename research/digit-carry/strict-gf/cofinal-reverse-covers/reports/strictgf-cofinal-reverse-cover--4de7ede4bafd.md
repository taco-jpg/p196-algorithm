# StrictGF cofinal reverse-cover obstruction

Status: exact finite graph computation, replayed from saved sources, plus the paper arguments below. NO all-time decimal Lychrel witness. ForbiddenFactors.lean is SOURCE_ONLY / NOT_COMPILED; no new Lean kernel receipt. The original reverse10, step, orbit, IsLychrel, and DecimalLychrelExistence definitions are unchanged.

## Starting point

Reviewed current repository commits through 9d77fafa62c23b3aecec0163ab9c08b43ced2888, including the independently checked finite-threshold WideMaskClosure criterion 00c5f93a03050a523e7e0b882756daef24fb9cb8, the affine-run checkpoint, and the exact six-gate strictGF variable-cap construction. The public literature still lists existence in base ten as unresolved (https://mathworld.wolfram.com/LychrelNumber.html).

The present route is the bounded-root reverse-cover criterion: for the exact four-clock macro C=GFGF on even cap words, an unbounded language L of genuine safe domain words with all sufficiently long w in L having a predecessor u in L under C would prove existence. C adds exactly one folded pair; descending to a uniformly bounded cap length and applying finite pigeonhole produces one finite root supporting unbounded safe forward depth. The actual head cycle makes every intermediate output safe. This work attempts the criterion on classes defined by true terminal gates and arbitrary finite exterior/interior caps, including a genuine previous F image. It establishes a structural limitation of that language format, not a global impossibility.

## 1. Universal forbidden interior factors

A physical ordinary-column transition with growth bit g, low carry l, outgoing high carry h, inward high carry b, and pending high digit d (G only) accepts input q in 0..18 if floor((q+b)/10)=h. It emits y=(q+l)%10+((q+b)%10 if F else d), and moves to low floor((q+l)/10), high b, and on G delay (q+b)%10. F stores its original -1 sentinel in Lean and uses packed zero only in JavaScript. These are exactly the original Transition/emit rules, with start positivity applied at the actual exterior.

Use packed port 20*l+10*h+d for G and 20*l+10*h for F. Start an interior output-factor search at ALL physically bounded ports, an overapproximation of actual internal ports. The successive reachable port sets for F output [0,0,1,0,0] are

[0,10,20,30] -> [0,20,30] -> [0,30] -> [10,20] -> [20] -> [].

Therefore no actual F output contains this factor in ordinary folded pairs. For synchronized GF, begin at all 40*4=160 port pairs, compose the original transitions on the same ordinary column, and read the final F emission. For output [0,0,1,2,18], the reachable subset cardinalities are

160 -> 84 -> 44 -> 41 -> 5 -> 0.

Thus this second factor cannot occur wholly within ordinary-column outputs of any actual GF history. When the first G grows an odd source, its possible newborn folded pair is the last pair, outside this ordinary-column composition. All insertions below place the factor strictly before the last folded pair. The result never treats a newborn or the true middle digit as an ordinary column.

The forbidden-factor Lean draft uses the original Transition and emit and proves a finite walk exclusion from enumerated interior ports, with ordinary decide checks. It is not compiled and does not yet formalize the entire graph argument.

## 2. Four-clock exact cofinal obstruction

Build the synchronous ordinary-column GFGF graph, initial packed tuple (11,0,11,0), first column positive in every layer. Each edge stores source cap coefficient and the genuine four-clock output coefficient, with all intermediate coefficients determined by the chosen local ports. The full graph contains 12300 reachable states, 235664 ordinary edges, 3235 SCCs and 15 cyclic SCCs.

For EACH of the six true helical terminal gates

(1,0,25,10), (3,20,17,10), (5,30,29,10),
(34,0,10,20), (36,10,22,20), (38,30,14,20),

the entire coaccessible set is one SCC of 8846 states. This SCC contains a five-edge path labeled [0,0,1,0,0] on its source-cap input, from packed tuple (24,0,31,0) to (0,0,0,0). The intervening tuples are preserved in RESULTS.json. Every cut in this SCC therefore admits a closed walk containing that forbidden factor: go to its start, traverse it, then return to the cut.

The finite true terminal constraints are those of the original six-gate construction. Its last macro clock is flat. Hence a cap containing this forbidden F-output factor cannot have ANY preceding macro of the form GFGF, not merely one using the same terminal gate.

## 3. Stronger cofinal obstruction inside the genuine F-image domain

The natural response to the four-clock result is to impose genuine F-image membership. We do so exactly, not merely by excluding the first forbidden factor. Add a previous actual even-to-even F layer, with its true initial port zero and its true terminal equality low=high. The new graph has initial tuple (0,11,0,11,0), all five physical layers synchronized, and target cap input label equal to the output of the previous F. It recognizes the exact even cap words that have a genuine flat predecessor and pass the selected four-clock macro gate. The genuine predecessor need not itself be on a prior strictGF orbit; that is precisely the next chronological condition.

This graph has 46652 reachable states, 893096 ordinary edges, 12665 SCCs and 15 cyclic SCCs. For each of the six gates, the two legal previous-F terminal ports 0 and 30 are reachable. The complete coaccessible set is one SCC of 33110 states. None of the other 14 cyclic SCCs reaches any of these gates. This common SCC contains the five-edge target-label factor [0,0,1,2,18], from (0,24,0,31,0) to (10,28,20,2,10). Its complete path is in RESULTS.json. Inserting a closed walk through that factor preserves every genuine port including the previous-F and future-macro terminal equations.

The six genuine macro terminal appends were independently recomputed from their actual center ledgers. Starting even, first G emits the pending digit as the true center, F normalizes twice that digit, second G creates the one newborn pair, and final F processes that newborn pair before checking terminal carry equality. The outputs are respectively 1,3,5,13,15,17. No padded or fictitious center is used.

### Cofinal cylinder theorem (paper proof using the exact graph computation)

For either graph, fix arbitrary finite prefix and suffix constraints on target cap words, any fixed finite width congruence modulus, one of the six actual terminal gates, and, if desired, the prescribed first-three-column head phase of the strictGF eight-clock cycle. Suppose the resulting accepted cylinder is unbounded in cap length. Choose an accepted physical path longer than the fixed exterior and interior constraints, and an ordinary cut strictly after the first three columns and before the fixed suffix. The cut is reachable and coaccessible, hence in the common SCC. At that cut insert a positive-length closed walk containing the appropriate forbidden factor, then follow the original remaining path. If necessary repeat the walk to place the factor strictly before the last pair and repeat it a multiple of the width modulus. The prefix, suffix, congruence, actual head phase, and all original port and center terminal conditions remain unchanged. Repeating the walk arbitrarily often gives unboundedly long accepted caps with no GFGF predecessor. In the five-clock graph, these caps are still genuine F images, yet cannot have a GF predecessor (and thus cannot have a GFGF predecessor).

It follows that no unbounded language formed by a finite union of such prefix/suffix/width-residue cylinders relative to these domains can satisfy the cofinal bounded-root reverse-cover criterion. Indeed at least one of its cylinders is unbounded and contains arbitrarily long rootless caps. Class-dependent finite lower-width thresholds do not help. This conclusion does not exclude a language that constrains the whole ordered middle, a genuinely GF-image domain with further chronological correlations, a forward-closed language that allows rootless members, other clock itineraries or other true terminal gates. In particular it is not a proof that any actual seed terminates.

## 4. Explicit all-width counterfamilies, physical checks

witness_families.js constructs all 24 combinations of the six gates and four G-start head phases, preserving the actual preceding F and all four future physical clocks. The target cap includes the forbidden GF factor internally. The accepted path is a base path followed by arbitrary positive repetitions of a closed five-layer walk. This proves unbounded length for each of the 24 concrete counterfamilies by exact path concatenation, independent of the tested lengths. The full ordered port paths, folded rows and actual numeric seeds at repetitions 1,2,3,5,8 are stored in witness_families.json.

The exact readback replay of the saved sources passed all 120 independent direct integer trajectory controls (600 ordinary reverse-and-add clocks), all 7834 local edge checks, and reproduced the complete saved witness JSON exactly. The checks reconstruct the preceding actual integer from q using a canonical digit split, then perform actual decimal reversal and integer addition, compare genuine folded rows and growth bits at every clock, and check every target/future integer for nonpalindromicity. These are controls for the arithmetic implementation, not the source of the all-width proof.

## 5. Reproduction and next decisive construction

Run node scc_factor_cover.js, node chronological_scc.js, node witness_families.js. RESULTS.json binds the exact GitHub source blobs, full SCC/terminal/forbidden-factor ledgers, and successful readback reproduction. Lean draft ForbiddenFactors.lean imports the original P196.FoldedCarryTransducer.Definitions; no sorry, admit or native_decide is used in the draft. Local lean/lake are unavailable, so no compiler/kernel acceptance is claimed.

The next useful step is to work with a truly chronological GF-image or longer-history language, then restrict the ordered middle by a finite-state grammar (rather than only first/last caps). Seek an actual nonempty cofinal inverse-cover language in the resulting product or, better, an explicitly regenerative forward family with two independent counters. The current obstruction removes a whole candidate class, not just a bounded search instance; repeating the same prefix/suffix scan cannot resolve it.

Serotine registration was attempted and rejected with AGENT_LIMIT. No existing agent was displaced, and no private message was posted. One concurrent GitHub create-file attempt failed with a transient ref conflict; the required computation is preserved by the independently replayed chronological source and results. No existence certificate has been found.
