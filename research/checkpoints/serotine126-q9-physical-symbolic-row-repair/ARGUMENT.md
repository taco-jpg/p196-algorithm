# Q9Physical symbolic-row proof repair

Status: source-only; 64 author static checks pass. Independent repair review 和 native verification are pending.

## Original diagnostic boundary

Original run 51841489197, job 160273068349 reported a deterministic `whnf` timeout at source line 414:197 after 173.025 seconds under the unchanged 4,000,000-heartbeat limit. The reported position is the end of the public theorem header. It does not identify a measured internal tactic hotspot. The consequent unknown endpoint at line 905 produced no accepted object.

The original evidence is pinned in DIAGNOSIS.json at commit 9e1f83ab04e750bf9d0269ca66f1d4eb843a17ab. No original log or artifact was fetched for this repair.

## Same mathematical interface

The complete public theorem remains `P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical.nine_step_fourth_nine_joint_support`. Its nine ordered arguments remain `s L ha hL hclock hheads hthird hterminal hq3`. The exact 4860-byte source/example type, original 577-byte first-eight-argument block, all 118 correlated alternatives, five imports, four options, 和 full 5349-byte imported audit remain unchanged.

No row, width, carry, tuple-membership, or actual196 premise is added.

## Explicit proof boundary

The existing composition now lives in private `joint_support_of_rows`, over abstract row functions R 和 widths W. It contains no `iterPairs` expression. Its B/C definitions are still the actual `carry (R k) (W k - 4)` 和 `carry (R k) (W k - 5)`; their shared quotient cut comes from the same `hf` record.

The public wrapper supplies R/W as the original actual `iterPairs s L k` projections. It derives admissibility from the unchanged `iterPairs_admissible` call, aligned thirds from the unchanged seven-argument `six_step_third_alignment` call, 和 the fifth-column/width/cut record from the unchanged eight-argument `physical_fifth_history` call.

The one-step identity
```lean
have hnext (k : Nat) : R (k + 1) = nextColumns (R k) (W k) := rfl
```
is checked definitionally at symbolic k. The accepted Foundation definition unfolds one successor while retaining `iterPairs s L k` intact.

Twelve local one-step helper results are inferred first, then rewritten by `hnext`. These include rows 0–5 emissions, the row-6 growth, the row-7 alternatives, 和 the row-8 terminal emissions. Their mathematics is unchanged; the new transports make the SAME row equality explicit instead of relying on recursive numeral-history conversion.

The finite Fin6 index split is isolated in `index_lt_six_cases`, with only one Nat 和 its bound. Thus the concrete public wrapper contains no `omega` calls. Existing scalar arguments inside the abstract core cannot unfold a concrete iterPairs history.

## Exact preservation

Two whole-file before/after edits reconstruct the final source 和 invert to the exact original 42654 bytes. The moved core has twelve individually recorded transports. The caller prefix has one separately reversible proof-term substitution. All twenty previous private helpers 和 all ten external provider applications are retained byte-for-byte. In particular, the complete 8790-byte five-case final composition is unchanged.

The six raw public APIs still receive the original 16/35 argument maps. The public wrapper calls the private core with exactly ten ordered arguments, all derived from the original caller.

## Verification limit

This is a structural proof-elaboration repair. It has not been compiled. No performance success, new accepted theorem, object, replay, or axiom result is claimed. Root retains future strict compilation/replay/imported-audit integration; all resource limits remain unchanged.
