# Native8 publication builder — source only

This directory preserves the exact native7 builder, its native7 plan and workflow, and the separate native8 adapter. The adapter has passed Python AST parsing only. It has not been imported or invoked, and no publication payload, proof plan, source freeze or workflow result is inferred.

The adapter reads a caller-pinned closed binding file after the actual native8 source freeze. It retains prefix6's original 243-pair base transport and binds the actual 282-pair delta, five opaque parts, unchanged delta transporter, and reviewed native8 wrapper. It creates a fresh output directory only. The original workflow controls remain unchanged except for counted native8/count/hash substitutions with an exact inverse check.

No Lean, checker, intake, predicate, graph query, Git mutation or workflow activation is part of this builder. Root owns final binding and invocation. See CONTRACT.json for the precise inputs and remaining gate.
