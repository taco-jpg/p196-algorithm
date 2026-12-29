# Native790 TwoHeadDiagnostic (checked theorem + separate diagnostic)

Lean4.19.0 strict -j1 source compilation and official same-object lean4checker replay both exit0; 30 printed theorem axiom endpoints, only allowed axioms. Imports Native790 UniformCycleSearch 42fb0dc3fdd2421f1fb2c4195e8b6a0f1eabd8b9 and #625 normalized-left/trim providers. Source SHA256 5a4df31452bb7ccf941e58fcac3c39a98d4cb6b51acc045e0810b444cbbdc009; object 54defc905df9e63d977841f0e2ef617b2fb00a42bc14ab8db0fab43054e3914a; gzip 7c5d61c97a6f1b9f0f7a40d6e91f044b2719975c72afbbecce0d6ef2cdcb672d.

## Exact checked scope
- Exactly 648 canonical two-symbol starts (positive first 1..18, second 0..18 different from initial core x=6 or12).
- Sound and complete bounded repeat detector run_repeat_iff for original normLeftUpdate trajectory; its width-bound semantics stop before any out-of-bound state.
- Conditional zero repeat-count excludes full original UniformCycle up to same width/horizon. The full 100-step zero count is NOT a kernel theorem here.
- Eighteen 36-start disjoint strict kernel period-two shards, all individually axiom-free; global theorem excludes period EXACTLY TWO across all 648 starts, independent of any width bound. This is NOT an all-period exclusion.
- Analytic bottleneck: descent from length>2 to length≤2 forces actual growth and trim≥current length−1, hence ≥2. Exact existing endpoint law then requires final 15 in phase6 with actual delay+low=7, or final 3 in phase12 with actual delay+low=3. Length≥4 needs ≥3 trims. A useful next route is to analyze reachability of those exact suffix-state gates while the first two surviving coefficients return; no uniform impossibility inferred. This consumes the existing trim law, does not rederive or claim its extension.

## Separate finite diagnostic, NOT kernel-certified
Independent folded arithmetic sample evaluator TwoHeadScan.py over all 648 starts, at most 100 original normalized left updates, left length limit50, stopped at first width exit, full literal+phase repeat, or horizon. Full CSV attached, Python SHA256 5e59666e66a83151da311104cf32bf56acf6174b6d44c20fa85474c843a29a07, CSV 62bc638d6cd5b315d3983346c1008bfbf637e2a827f2600baf5eaad6d4301969.
Observed 643 width exits (depth76..100), 5 horizon exits, 0 repeats. Survivors: ([3,13],12) length48; ([7,7],6) length49; ([14,5],12), ([14,14],12), ([15,3],12) length50. 31855 trim0, 25708 trim1, 91 trim2, 10 trim3; no descent to length≤2 after visiting >2 among these tested traces. No right-cap completion attempted because no left return observed.

Original exact Lean normLeftUpdate VM targeted cross-check (TwoHeadControls.lean): one sample width exit ([1,0],6) at90 length51 and ALL five horizon survivors match status/depth/final length. Separate full exact provider VM evaluation TwoHeadEval.lean was intentionally interrupted after several minutes without complete output to avoid costly redundant execution; NO full exact VM or kernel claim for the 100-step count. Reproducible Python CSV and observed targeted Lean VM logs attached. No concrete full cycle, actual196, or universal negative claim.

Axioms:
```
'Native790.TwoHeadDiagnostic.starts_exact' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.starts_count' does not depend on any axioms
'Native790.TwoHeadDiagnostic.probe_complete' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.probe_sound' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.run_repeat_iff' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.no_repeat_count_excludes' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.bounded_repeat_exclusion_consumer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.TwoHeadDiagnostic.descent_to_two_needs_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadDiagnostic.descent_to_two_endpoint_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadDiagnostic.head1_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head2_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head3_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head4_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head5_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head6_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head7_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head8_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head9_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head10_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head11_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head12_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head13_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head14_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head15_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head16_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head17_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head18_period2' does not depend on any axioms
'Native790.TwoHeadDiagnostic.head_period2' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.starts_period2_no_return' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadDiagnostic.two_head_period_two_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]

real	1m10.787s
user	1m9.530s
sys	0m1.033s

```

Official replay log:
```

real	0m42.760s
user	0m39.431s
sys	0m3.203s

```
