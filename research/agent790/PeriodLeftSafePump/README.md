# PeriodLeftSafePump
12 principal checked original Lean4.19.0 declarations. Strict -j1 -DwarningAsError=true, official lean4checker same-object replay exit0. Allowed axioms only. Dependencies: PeriodLeftPump f0cd960a4942c219b689f0832d7a4e95bc7938fa and #625 LiteralNormalizedBadAlias (stable_immediate_bad_iff). Not independent dependency rebuild.

Safe fixed-period left width bound: for any passing checkUniformCycle at T, bounded_checked_cycle supplies a passing checkUniformCycle at the same period with every phase left width <=46^T*(T+1)+T+1. Stronger bounded_safe_cycle preserves all original right/center traces, core symbols, actual overflow and normGain, exact FiniteBad at every phase. No actual seed entry is preserved or assumed.

Original stable core 6/12 means forbidden 0/11 pattern impossible; immediate FiniteBad iff phase6 and every cap pair/center <=9. Keep a >9 witness on left where present. At each common cut augment the entire T-vector of exact original states by monotone aggregate count of row prefixes containing >9. Count <=T, so pool cardinal 46^T*(T+1) (not 2^T). Equality implies every row's high-prefix bit unchanged; deleting the band keeps an original >9 witness whenever one existed. Exact original stable-port row splice and right/terminal preservation from PeriodLeftPump, period gain unchanged and all one-copy guards preserved. Strong recursion on initial left width until all phase left widths meet bound, avoiding any large enumeration.

This is a conditional fixed-T reduction, not a bound on T or right widths, proof of existence of any passing cycle, preservation of actual entry, claim of 196 outcome, or global DFA exclusion. Right pumping/combined bound #279 separate.

Source SHA256 cda5cde48b4fbaa4ef26512117fea31d6048e206ecd8f21ba8089b9d38f8c4d2; gzip object SHA256 0d2d888380333431961d47cd02ce3d17e7dcc549a10d785a82928cc578a5db33.
