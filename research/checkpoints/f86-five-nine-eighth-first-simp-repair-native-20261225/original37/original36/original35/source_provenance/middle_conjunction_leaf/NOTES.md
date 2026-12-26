# Middle conjunction-leaf proof repair

Status: SOURCE_ONLY_UNCOMPILED. Independent source review 和 bounded native verification remain pending.

The original attempt failed at the final ordinary `decide` after `Fin.forall_fin_succ` expansion. The original log reports a missing `Decidable` instance for the expanded conjunction. No exact exhausted synthesis limit was instrumented. The original 35 accepted-input/runtime guards passed; no Middle object, replay, imported audit, or FiveNine compilation was accepted.

The single 54-byte proof span becomes 101 bytes. `imp_and` distributes conjunctions below the existing closed antecedents. `repeat' apply And.intro` recursively creates separate leaf goals, then `all_goals decide` uses the original ordinary decision mechanism on each closed leaf. This avoids asking one typeclass synthesis invocation to construct the entire conjunction decision tree. Actual elaboration/resource fit remain unobserved.

The exact forward/inverse delta preserves every other source byte: 37 theorem headers, six definitions, 128 progress markers, 7,128-byte public suffix, imports, options, the complete Middle audit, 和 unchanged FiveNine source/audit. No premise, axiom, resource limit, native_decide, or accepted numerical result is introduced.

The immutable original failure is the sole parent. The packet retains original source/audit/log/run/outcome bytes 和 exact Lean 4.19 primary sources for the APIs used. Static checks are author checks only. No compiler, checker, replay, provider transfer, artifact acquisition, workflow activation, or ref update occurred in this task.
