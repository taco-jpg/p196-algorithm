# Independent source/API review: actual [9,14,10,3]

Status: SOURCE_API_PASS_NATIVE_PENDING. This is a complete source and API review, not Lean compilation. Current source and audit are both pinned to 560d2b10061f868df7367d03ceeea8bf17c5032e. R134 authored the candidate; /root/v1_minimal_review independently inspected its 47 complete declarations and both full imported examples.

## Result

No source, mathematics or API blocker was found. The first incoming edge has reflected fourth carry1, and the old fourth2 public theorem is not used. The exact common actual history is [9,14,10,3] <-NG [4,17,4,11] <-NG [2,8,12,5]. The third incoming row retains both NG [1,4,6,2] and G [11,6+9*z,15,9]. The former has a fourth SAME growing predecessor [10,3+9*b,12,9]. Both b and z bits remain.

Every canonical orbit clock, width relation, full nextColumns join and five-entry low/high carry vector is preserved in the public theorem. The first high vector is [0,1,0,1,1]. Terminal growing widths4/5/6 fail reflection, width7 fails central parity, and width8 identifies carry4=1 with carry4=0. Terminal width is therefore at least9. The actual canonical r@(k-3) and the existing Foundation bound 2*N <= (k-3)+7 yield k>=14, and k>=16 in the nongrowing arm where N>=10. Both arms give original W>=10.

The eight new/adapted private declarations and two public proofs were read fully. Thirty-seven literal private bodies are authenticated against four complete donor sources. Only the accepted Foundation is imported. The source-reviewed donor modules remain separate scopes; no accepted object or old scalar proof was replayed.

## API and reproducibility

The two full public/expanded raw types are1023/4010 UTF-8 bytes, trimmed1017/4004, with nine explicit callers each. All four maps are included in COMBINED_REVIEW.json. SHA-string source/audit origin aliases and nested path/bytes/hash fields satisfy the current strict standard contract.

The independent checker passes139 checks, with62 additional report-contract checks. INPUTS.json preserves22 complete ordinary bodies totaling1627270 bytes, including the entire source/audit, all immediate donor source bodies, the relevant Foundation source, the two separate donor genuine reports, the strict adapter, author custody documents and accepted-provider metadata. Author340+27 is attributed separately, with zero execution of the author suite in this review. reproduce.mjs checks complete returned results without network, Lean or any original acquisition. Node CLI execution was not performed by the reviewer.

## Limits

Neither terminal family is asserted to occur in orbit196 or to be locally realizable. The whole FamilyF is not excluded, no global descending cycle is proved, and P196 remains unresolved. Actual Lean parse/kernel/axiom checks are still pending. No source correction was requested. The author's one token-array observer correction is preserved separately and changed no source/audit byte.
