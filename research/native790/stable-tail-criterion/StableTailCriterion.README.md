# Exact stable-tail terminalization iff for original normalized left returns
Native #790. StableTailReset proves a trailing stable 6/12 input cell resets the reverse carry: any two admissible one-bit prefix trials have same original overflow and equal output except possibly last sampled cell; outputs membership implies one shared trial witness. StableTailCompletion proves the literal original one-step consumer with source left width+1<=n, target width<=n, canonical target and correct phase: trial over n+1 samples must equal actual clock and normalized left target. StableTailCycle defines TailPath: legal common-width n+1 rows ending in two stable phase cells, actual shared prefix outputs membership every step, correct phase toggle and closed row+phase. Trim each row to canonical state. The theorem recovers the actual legal original left return and ALL intermediate literal states and clocks; earlier return iff exact same padded row and phase. StableTailEquivalence proves converse, with explicit sufficient padding width initial left length+T+2, and prescribed_return_iff for exact initial state and prescribed clock. EightStableTailCriterion specializes exact existence iff T8/G4 and alternating flat-first TailPath after legal reanchor. Such a path is primitive period8 (no earlier equal row and phase) and sample width>=6. No actual passing tail, no arbitrary width scan, no right/center/sep, actual196 or global no-DFA claim. This is an exact remaining finite-path reachability criterion.
Dependencies immutable 50eb051b9d06dca58418b0f0b17382df21cc0be8. All five strict Lean4.19.0 source compiles -j1 -DwarningAsError=true and same-object official lean4checker replay exit0, 16 printed principal endpoints only permitted axioms.
StableTailReset
7975f6596de228c5d5cf3c04b1240fa80f5526964f0425f65ab05e50e80f55ec  StableTailReset.lean
44895a0d9ac878fabb3f6131b3eb882ad433f633196d6c4967f2bf61604cb70e  StableTailReset.olean.gz
StableTailCompletion
6a23c17873387ca5507cd7d295b5dc9e892a27cc063c4df9e5eb571cb9727e67  StableTailCompletion.lean
fe3c197d70de3dfb9b73cc498cc219d4d93f004ebfddc9cc737010747492cd1f  StableTailCompletion.olean.gz
StableTailCycle
c70d977bb4d75143ceaf00d09de2d226b7897177bc7f76cc78b37d0141b7affa  StableTailCycle.lean
1831996b5d61e2740501acb5d798a59c6254edff308bd314639409c8bd29ed2a  StableTailCycle.olean.gz
StableTailEquivalence
06063c8a95589b52b818fdd6b12ffc0f24a8485b9bbd1609625035a064a8b622  StableTailEquivalence.lean
38408ea4950ece5e78b4269a32c2666cd96d764ea7c77a8c9ba446a26ba0d30e  StableTailEquivalence.olean.gz
EightStableTailCriterion
176d4e5f352483ab37a21c8231a2743d70a8474dabdf903cfbbb71bff4060258  EightStableTailCriterion.lean
a66064cf33f97f9e8a38b4d0aa8f2fe4670fe6cfb798d1feb0328c0996b5f1bb  EightStableTailCriterion.olean.gz
