# Robust chiral body and actual centered caps

**RobustChiralRing** (exact blob 3ebd0e2e5a5ec5714024793832f9514c93d799ee): 54 nonhomogeneous p3 ring profiles, permutations of (a,9,18−a), closed under both exact F and G transitions with genuine high coefficient in every phase; no prescribed clock necessary in the bulk. A finite real exterior and center are required.

**RobustChiralCenter** (exact blob 48c6ed6d6373f0ffb092cab885c2b47a51813353): two genuine strict FG (flat then growth) local center collar cycles, length at most one, actual physical Walk/Terminal and arbitrary p3 repetition. A 12-clock wrap adds a three-pair block if a compatible exterior is supplied. Both source modules independently strict Lean4.19 and official lean4checker exit0, six endpoints each, only propext and Quot.sound or no axioms. Imports original dependency archives plus Recovery962P53Chiral3Center in ../constructive-interface. No actual finite decimal Lychrel seed.

**Stationary exterior obstruction (exact arithmetic graph, NOT kernel-proved)**: source f2f933a6bf248cb0d10a8a10bfd965b3395f9587, independently executed on both true center profiles. Cyclic labeled predecessor graphs have states/edges D0 12/12, D1 14/20, D2 24/38, D3 34/60, D4 60/114. D5 exact combined strong bisimulation equals D4, 60 classes, four refinement rounds. True head gate absent D1..4. This excludes stationary exterior continuation for these target profiles across spatial length and temporal period multiples, not moving interfaces, other profiles or general Lychrel existence. To reproduce, prepend `const notify = console.log;` and append `for (const C of CAPS) console.log(search(C));` to the exact JS source, run Node. A moving seam is the next target.

## Pure-ring head obstruction

`PureRingHeadObstruction.lean` (exact blob 17cd9a367c55455b2bfcca5a789d2df71613f3a5) independently strict Lean 4.19.0 and official lean4checker PASS, six endpoints with only standard axioms. `no_ring_head` rules out a positive genuine head cut whose physical ports wrap around a finite circular ring under cofinally many growth steps, with no temporal periodicity assumption. A true growth head forces a previously adjacent zero; backward transport makes the entire ring zero. This does not exclude compensated raw rings whose head port differs but emission agrees, or positive exterior collars.

## Strict FG nonextreme head obstruction

`Recovery962StrictFGNonextreme.lean` exact blob caf8bf238651fed884b41c3551367fd22f3eab3e, independently strict Lean 4.19.0 and official lean4checker PASS, three endpoints only standard axioms (rank gate axiom-free). No nine genuine G→F macros from head 17 to 8 to 17 when halfwidth is at least 8 and first four raw coefficients in both phases are nonextreme (avoid 0,9,18). Free inward carry is allowed. This forces an extreme/neutral anchor for any such strict-clock construction; arbitrary clocks are not covered by this checked theorem.
