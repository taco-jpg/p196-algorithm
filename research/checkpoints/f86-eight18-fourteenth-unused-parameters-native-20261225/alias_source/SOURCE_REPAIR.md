# Exact alias normalization after the actual TwelfthZero failure

The actual compile log at source line 689 reports the goal headed by `T B N 9`. The local equality returned by `ng_step` is headed by `nextColumns B N 9`. The accepted definition of `T` is exactly `nextColumns`; the inserted `change T B N 9 = _ at h` states this definitional equality explicitly before the existing rewrites and `omega`.

There are exactly two identical insertion sites. TwelfthZero is an observed compile-failure repair. Thirteenth is an unattempted static-only copy repair. Exclusion, Joint, all four complete public types and all four audits stay exact. The earlier source review is historical and is not current approval. No proof, model, controller, helper, original endpoint, or ref action has been executed for this successor.
