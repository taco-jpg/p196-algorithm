# Original25 to28 forced second coefficients

Status: complete Lean source; independent source review PASS. Actual compilation, official replay 和 endpoint audits pending.

Three endpoints prove original25second≤13, original26second≠14, and the unconditional joint result: actual25/26/27/28 second coefficients12/5/13/7, with actual H25(2)=1 and H27(2)=0. Every endpoint assumes only original caps and independent b0/80/160; no extra width hypothesis or arbitrary carry is introduced.

The moving24 inverse bounds25second. A stationary25 inverse would require25second17 if26second14, contradicting that bound. The actual28→29 head edge and actual27→28,26→27,25→26 depth2 edges then fix the full joint conclusion. The four direct public imports are accepted foundations; no pending research theorem is consumed. This removes the second26=14 branch from the earlier phase26/27 analysis without claiming P196 or original caps decided.

Current sourcec04b9e4186824574f7ebc7e273e4579923cd5171,15305 bytes,SHA2562d93ef1e7dae814430553f85aa764f01fc246c5edebf5d45b6dfb7f59ee98f47. Nine private helpers are credited byte-exact copies; five new inverse lemmas and three actual-row adapters are included.

Independent review:8c1deb7a9ec0a3aacbeee09773aa4accd0e42e3d,7201 bytes,SHA256 a0b9dd34ae41db95e5ffd7e356c7ed87d1bcca76599e18950fa0a36161531326. Review found no concrete source/API/math defect; it executed no compiler, replay, solver or census. Source bytes remain unchanged.
