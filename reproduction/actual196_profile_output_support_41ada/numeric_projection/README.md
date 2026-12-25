# Original P196 output-support projection

This source-only adapter adds the weaker `not Z(s,out,a,p') or exists b Group(s,a,b)` consequence of the reviewed ProfileOutputSupport witness. It uses the exact retained 248 applications 和 existing SuGroup/Rc singleton aliases. The full output-transition conjunction remains a separate theorem; this emitter omits that transition literal 和 claims no converse or complete numeric-CNF equivalence.

API: `add_profile_output_projection(learner, vendor_dir, table_path, *, closure_record)`. The caller must pass the unchanged full incoming closure record explicitly by keyword. The adapter checks pinned sources, table bytes, strict ID types, complete relevant namespaces 和 every required lookup before adding clauses. It uses no IDPool allocation call. A started flag prevents silent repetition after partial emission.

The planned count is `248*N^2` clauses with `N+1` literals each 和 zero variables. At N=36 this is 321,408 clauses 和 11,892,096 literal occurrences. These are formula forecasts, not executed emission results. Existing closure, finishes, safety, seed, samples, prefix constraints, unknown cutoff, proof capture 和 candidate checks remain required.

The four reused guard/parser function bodies are retained exactly with their original sources. No old encoder, row census, control, solver or proof was invoked. `first_controls_plan.json` is an inert plan; its executable controls program 和 independent review are still required. The new Z1/8 theorem must pass strict compilation, official replay 和 ordered audit before any adapter/control dispatch.
