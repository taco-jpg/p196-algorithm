# Native #790 source and same-object replay

Scope: actual cofinal even-width growth entries, head in 1..10; original coefficient-low crossing for heads ≤9, residue-low (one step) crossing for head 10, both against genuine terminal cut, no fictitious center. Actual high/residue-high interior obstruction. Terminal suffix may be empty; no nonempty low suffix or all-N bound. Fixed-rule cross graph bipartite under legality/acceptance, so cannot produce any triangle by that rule alone. Conditional Closed+Safe seed actual acceptance; no actual P196 verdict.

Lean 4.19.0 commit 6caaee842e94, Release, original imported provider environment, narrow module only.
Commands: lean -DwarningAsError=true -o LowCrossOccurrence.olean LowCrossOccurrence.lean, exit 0; official lean4checker LowCrossOccurrence with same object, exit 0, empty log.
Provider direct imports source/object:
LiteralCapConflict.lean sha256 49f7b57b1129e2b26b8b2d2bce48993bb9ab71d972abe0e6fe7d240ec4b29526 / olean 71bc1032dbd712aa4e3a899671960fa881ce7e0ff934ff61fad962aa8219b04e (provider #625 exact publication 8e8baeca02eb0c34ddf993d327c08b7a49562929).
CoherentCapWidth.lean sha256 07b44c23788b0d914fb65d5a6da774fae1aae1afeed85ab3e36920c34e1bb1ad / olean 320f9bf73e799d1ac7595bc77a917a09d04a2e20bd77421231d96a0e5778b3ef. Both provider replay logs empty, no fresh provider recompilation claimed.
Source SHA256 6f7b8db4ef0dcd36627bf36007438999384ed0f29214acf2d4dfa8d29a26dfa8
Object SHA256 94d1623e1c42b5601de0c1414d26068251d7e3746ed4f07b2fb638eb722b1103
gzip -n object SHA256 bbbb4aa1814c0622e2f5c387ab88218f99bf3e2b3f9ae5691547d7a6a2090986
Compile log SHA256 88c5e6dcde777a60c6ffbe1a10140c57900de55c72b327d17159501539fb8208
Replay log SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
Actual strict compile/axiom output:
```
'Native790.LowCrossOccurrence.even_small_head_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.LowCrossOccurrence.width_first_cross' depends on axioms: [propext, Quot.sound]
'Native790.LowCrossOccurrence.growth_head_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.LowCrossOccurrence.cofinal_even_growth_head' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.LowCrossOccurrence.cofinal_actual_cross_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.LowCrossOccurrence.residue_cross_state_separation' depends on axioms: [propext, Quot.sound]
'Native790.LowCrossOccurrence.even_word_small_head' depends on axioms: [propext, Quot.sound]
'Native790.LowCrossOccurrence.low_cross_edge_bipartite' does not depend on any axioms
'Native790.LowCrossOccurrence.no_low_cross_triangle' does not depend on any axioms
```
