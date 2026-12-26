# Head12 low-second carry substitution repair

The only Lean edit inserts `clear hc` before `subst c` in the private same-word physical join. The actual failed native attempt selected `hc : c = exitCarry R.reverse 0` instead of the independently proved `hc0 : c = 0`; six dependent fields consequently retained a symbolic inlet. The source statements, complete words, all inlets/outlets, terminal2/16 equations, imports, options, resource limits and raw proofs are byte-identical. Deleting the inserted line recovers exact07ab.

The original source-only packet and Root full mathematical/API peer are retained verbatim as history, together with the actual failed receipt and full compiler log. Its raw audit output does not constitute module acceptance. This successor is unexecuted/native pending. No accepted proof was recompiled or replayed.
