# Exact nineteen-letter Parikh matching at one original physical C witness cell

The earlier two-loop family at mixed node `(1,28448,5993)` has a full alphabet of independent **source** letter-count directions with the same original paired carry, HC source observer, and C target observer endpoints. The original entrance is [6,1,0] → [12,2,0]. The final physical slots are source 4 and target 7; original terminal extra is none.

* 0: [0] → [0].
* q=1,…,9: [q,0] → [2q,0], with each individually checked intermediate node in HCParikhLowArcs.
* q=10,…,18: [0,q,0,0] → [1,2(q−10),1,0], using the original common first node (12,28448,6139), q-dependent middle node, and common last node (1,28520,6139), checked in HCParikhHighArcs.

All segments return to the exact SAME joint node, and therefore concatenate in arbitrary order with shared original carry semantics. For each nonzero q, its source segment contributes one q and only zeros otherwise. After matching all nonzero coordinate counts modulo p, independently use the zero loop to match count0 and achieve an arbitrary length cutoff. There is no assumption of independent per-letter carry choices.

`parikh_C_all_letter_matching`: for every positive natural p, every B and every source count vector represented by a list v with outside-alphabet count residues zero, there exist **physical original** words u,w, B≤u.pairs.length, full `ParikhResidueEq p u.pairs v`, original `Link u w`, exactly fixed source/output profiles and literal centers, and strictly lower C rank for BOTH source parities. This includes every alphabet-valid source word's count vector. No source word count0 lower bound beyond B is needed in modular matching. The result does not establish matching for all HC cells, arbitrary transition monoids, a full commutative-memory obstruction, actual 196 occurrence, or the unrestricted DFA theorem.

A scalar bounded graph inspection (diagnostic only) found 258 reachable vertices, 84 in the selected SCC, 860 labelled internal arcs. The theorem does **not** depend on correctness/completeness of that scalar census; each used literal arc has exact original Lean verification.

Four modules, 49 endpoints: strict source build under Lean 4.19.0, official lean4checker replay of exact unchanged retained objects and fresh imported signature/axiom audit all exit 0. Only propext and Quot.sound occur. The exact failed source/logs are archival only and not part of checked source modules. The initial stack overflows were caused by recursive simp with eq_comm, corrected using explicit four-way equality branches. Sources/receipts are detached immutable Git objects, no new branch/ref.
