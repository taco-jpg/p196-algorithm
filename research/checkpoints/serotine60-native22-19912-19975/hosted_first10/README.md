# Retained-object continuation for the original first10 scope

This held candidate restores three exact objects from run `51656787785`, artifact `17797008510`, then permits native execution for only seven unfinished transport modules. All ten proof sources 和 all ten audit sources are byte-identical to the original executed profile.

| Scope | Modules | Endpoints | New native stages permitted |
| --- | ---: | ---: | ---: |
| Original accepted dependencies | 5 | Existing dependency scope | 0 |
| Two retained direct modules | 2 | 4 | 0 |
| Retained transport `19912_19919` | 1 | 24 | 0 |
| Remaining transports | 7 | 162 | 21 |
| Original combined first10 scope | 10 | 190 | 21 |

The remaining endpoint counts are `24, 24, 24, 21, 24, 21, 24`. The candidate does not establish original global trace bindings or resolve P196. Initial/global/core-consumer modules 和 shared360 are outside its execution scope.

## Original evidence 和 recovery

`prior_hosted/artifact.zip` is the complete unchanged original artifact: SHA-256 `3b356de2be4ea0fbcdedffd56766b92a67650aa46ae72084ab3eb4ac6344a5cf`, 1,925,201 bytes. Its immutable original route is GitHub artifact `17797008510`, run `51656787785`, source commit `16d7872e5461ef00363086f5400b3e5aeba31be7`; the permanent checkpoint is commit `208a773f6c78371a08f2c5a7f7b162e1bbd7f5c2`.

The original workflow concluded `failure`. Nine native processes nevertheless completed with exit code zero: compile, replay, 和 audit for each of three modules. The last audit receipt retains its original `FAILED` status because the old printed-header parser rejected a theorem with bound parameters. Its source, object, imports, runtime, executed audit, 和 before/after identities remained unchanged. The separate evidence-recovery receipt 和 independent review establish the narrow parser false negative; no native stage was repeated.

`prior_hosted/actual_audit_recovery.json` retains the complete recovered acceptance record, exact printed statements, original member hashes, 和 all original receipt references. `prior_hosted/recovery_independent_review.json` independently binds that record. `prior_hosted/member_manifest.json` accounts for every ZIP member. The original failed receipt is never replaced or rewritten.

## Controller boundaries

`previous_runner.py` 和 `runtime_reuse.py` are exact copies of the executed controls. The new `runner.py` subclasses that runner, restores the three accepted objects, checks their original complete input contexts against the current restored runtime/import closure, 和 bypasses all their native stages.

`portable_common.py` differs from its retained original only by importing the independently reviewed `typed_header_parser.py` 和 replacing the old audit-header predicate. Proof sources, audit source text, axiom policy, compiler, checker, five accepted dependencies, strict flags, 和 resource bounds are unchanged.

Native commands are restricted twice to the seven remaining modules. A second native attempt for any stage is rejected. Completed stages can only be reused from unchanged accepted receipts. Workflow history must contain exactly the registered predecessors `51655127097` 和 `51656787785`; any unregistered run or `run_attempt > 1` blocks execution before runtime restoration. The original zero-native predecessor remains separately identified.

Each permitted native process retains the original 3 GiB address-space bound, one CPU, 1,200-second CPU/wall bounds, serial execution, 和 strict Lean options. There are at most 21 new native processes. Original accepted dependencies 和 all nine prior completed stages have zero re-execution.

## Local preparation 和 parent release

The default runner path validates only sources 和 retained evidence:

```bash
python3 -B runner.py --pins pins.json
```

Preparation uses local immutable inputs only:

```bash
python3 -B prepare_continuation.py --bundle .
```

The profile remains `preparation_hold: true` until an independent review binds its exact digest. Only the parent may provide the actual coordination reference 和 release it:

```bash
python3 -B release_profile.py --pins pins.json \
  --review /absolute/path/to/independent_review.json \
  --coordination-reference 'actual parent release reference'
```

The release tool preserves the held profile, pins the independent review, changes only release metadata, 和 emits the final workflow digest. It performs no native execution, network access, or publication. The parent owns publication 和 launch.
