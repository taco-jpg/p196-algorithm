# Actual196 A0: the first odd interior coefficient is nine

Status: two new Lean sources are published; independent review 和 strict compilation, replay 和 imported-axiom audit remain pending. Decimal196 is unresolved.

## Incremental claim

The existing Interior theorem retains one genuine canonical history:
e at t−1 of width L, f at t−2 of width L−1, g at t−3 of width L−1, 和 h at t−4 of width L−2. Its carry clock is 0,1,0,1. The first unequal mirrored digits of f were restricted to (2,3) or (4,5), with the corresponding folded coefficients p_i=5/q_i=2 or p_i=9/q_i=4.

The new consumer removes the (2,3) alternative while returning the same e,f,g,h,i,j. No extra assumption is added to the old public hypothesis. All four actual row equalities, the complete ShortBlocks word, the later CarryIsland alternatives 和 L≥2m+14 remain present.

## Complete-row obstruction

Set N=L−1, p=columnSum f N, q=columnSum g N, 和 r=columnSum h (N−1). The actual overflowing transition from r to q is retained over its whole width.

A mixed nine port consists of r_i=9, outgoing low carry of r equal0, mirrored carry of r equal1, outgoing low carry of q equal1, 和 its matching mirrored carry equal1. The new core proves that this state is impossible in a complete overflowing source r.

The proof first derives a uniform successor rule from the exact physical folded carry equations. A mixed nine port forces the same state at the next index. Iterating on the same r 和 q reaches the true final index M−1, where the low carry would be0. That contradicts the given actual terminal carry r M=1. This is an unbounded-width induction on a complete row, not a finite sampling argument.

## How the actual A0 word reaches the obstruction

The complete ShortBlocks word is the actual f→e output. Before the first odd p coefficient, the zero carries in q imply p=2q. The accepted source-port restriction gives p in {0,14}. The new EvenPort invariant follows this actual word together with r's physical carries.

The actual outer14 in p forces outer7 in q. Because r is the genuine shorter overflowing predecessor, its outer value is16. The accepted small-outer nonoverflow theorem excludes the misleading small alternative.

If the first odd p coefficient were5, the next two exact grammar transitions force q12 和 r9 with the mixed carries above. The core then excludes that state by following the same r all the way to its own terminal boundary. Hence p_i=9, q_i=4 和 the actual f digits are4/5.

## Prior-work boundary

RegularInverse supplies exact generic prefix inverse semantics. ReflectedRun synchronizes a forward run with its reflected suffix. ZeroGapANine handles the complete nine-filled A word at its specified width. Those exact bodies were compared 和 are attributed as prior work. The present incremental theorem uses the same actual fourth predecessor to remove the first-five defect at the larger free-width interior.

The earlier Interior theorem, its CarryIsland extraction, 和 the repaired NineRun theorem are dependencies, not newly claimed results. Original NineRun failed in its hosted strict run; its current two-site successor has unchanged public headers 和 middleRow definition, with a separate repair package. That failure remains visible.

## Remaining frontier

The coefficient-nine branch remains possible under these restrictions. The four later low-carry onset possibilities remain p_j∈{0,5,9,14}, paired with q_j∈{10,12,14,17}. The original B route also remains open.

Next work must retain the actual r→q→p transitions 和 the same canonical witnesses while constraining this coefficient-nine branch. No temporal ReturningRightCaps consequence is asserted.

## Evidence

Core: b2e29982b4547681dc9069fab389560acd40d5bb, SHA256 313ff6bc40d6414f53974a29b363c639c5299d6b69fed3919a953bcdbfe3b661, 3769 B.
Consumer: 7e04aa758c678ad30e62bbebc45bfeb104458d0a, SHA256 a566c254d39cc3333942742a3521dad91cee0ec67cd8c6f2be9ce67d4cbaeb45, 18243 B.

The author audit has461 exact text/metadata checks 和12 manual source dispositions. It binds30 API excerpts from9 defining sources, a143-module closure (137 accepted identities 和6 pending sources), 和24358 supplementary scalar assignments. These are not Lean kernel verification.
