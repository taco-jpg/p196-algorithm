# Finite fourth-stream terminal correction — source-v2

**SOURCE ONLY — UNCOMPILED.** This checkpoint preserves four complete Lean drafts plus their exact dependency pins 和 root's source review. It establishes no new Lean-verified theorem. No compiler, kernel checker, graph query, native proof gate, active-tree change or ref update was performed by this work.

Research direction: p196-fourth-finite-terminal-rank-composition, fence1. Coordination: issue481/comment8043804621. R4 confirmed no competing relation-to-Step bridge in Serotine1166. Their checker is unchanged.

## Source-v2 refinement

The two checked_* endpoints now require reference-clock equality only at checked source indices:
    forall s, s<T -> d.u s=uniform s.

The original projected v/k functions, complete bounds 和 guards are retained. Each existing edge is rewritten with the local equality at its own index. There is no new congruence theorem, changed conclusion, import, or endpoint name. The other three Lean sources remain byte-identical to source-v1.

source-v1-to-v2.patch is the exact minimal source diff. semantic_delta.json records this proof change separately from finite_core_dependency_delta.json, which binds the already accepted FiniteCore object 和 receipt. The accepted FiniteCore object is 27400fb86d03eaa877645da3d5964c9ed6ea65ac53ad41bf160690b7805f0b66; receipt 7ef08fc1044d8d5d32d11fc7a55b16bb9ee78856 records all three passed stages. No object was decoded or replayed again here.

## Exact mathematical transport

The arithmetic bridge uses the original ThreeTailStep 和 StationaryTripleCycle definitions. A stationary ThreeTailStep supplies source Valid 和 the three target updates. Original Step additionally requires Valid of the target; the update equations do not imply it.

The witness contract is definitionally the body of ProjectedFourthUpTo on the existing reference clock. The same v/k functions remain throughout, with every original terminal bound, visible quotient b=(v+k)/10, odd guard 和 absolute-time parity. The coefficient/witness streams are not assumed periodic.

If N+1<=T, a witness for T projected edges supplies N original Step edges: each s<N has s+1<T, so its actual target is another checked projected source. With explicit terminal Valid of the same witness at T, all T original Step edges follow.

For core membership at 2<=t 和 t+7<=T, choose N=t+6. Then N+1<=T, so the accepted original-Step two/six consumer applies to that N-edge path. This yields a sufficient two/seven margin without terminal Valid. Explicit terminal Valid retains the original two/six margins. Seven is not claimed optimal.

The encoded vertex is exactly the supplied observed w,z,x,b tuple. Its quotient equality follows from the unchanged witness bounds. The final source composes the R4 finite checker with this bridge; it remains dependent on the uncompiled R4 Finite module 和 pending concrete rank gate.

## Terminal obstruction, including every possible terminal port

The exact projected edge has reference value2, high flag true, source(v,w,z,x,k)=(0,0,8,2,0), target(v',w',z',x')=(0,0,8,10). The projected fourth domain permits v'=0; its retained target updates are0,8,10.

At the next phase, any Valid row with retained triple(0,8,10) would imply v<=18 和 k<=1. Its entering quotient is at most1, so lowZ=0 和 lowX=0. The boundary equation becomes (4+1) mod10 +4=8, hence9=8. No terminal fourth value or inlet repairs this triple.

The Lean draft contains this all-port negation plus a complete one-edge ProjectedFourthUpTo witness: v=k=b=w=0, z=8, x(0)=2, x(t)=10 afterwards. Its odd-guard horizon is empty. The example exposes the terminal gap; it supplies no physical-realizability inference.

## Dependency status

input_sources.json distinguishes accepted existing imports, historical R4 passes whose objects/raw receipts were lost, source-only R4 Finite, source-bound actual acceptance of StationaryTripleFiniteCore, 和 pending concrete StationaryTripleCore.

R4 confirmed in Serotine1262 that gate014 uses SIX INDIVIDUAL MODULES, preserving the exact Stream/Finite import identities. Optional StationaryFourthComplete is not selected. Gate014 was unclaimed/unrun behind011 at this checkpoint; no actual new R4 accepted tuple is asserted.

targets.json lists all four modules in dependency order 和 the 22 exported endpoints. root-source-review.md records the completed source/API review. Actual acceptance still requires strict compilation, official replay of the same object, imported endpoint axiom auditing, 和 retained source/object/evidence bindings. No such new gate was launched here.
