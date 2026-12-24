# Exact next exit after a shortest X07 return

**LEAN-VERIFIED.** Base 10, every original width `h>=3`, ordinary reverse-and-add.
At the new exponent `h+1`, let `L=10^(h-1)` and `p(t)=11t(L-1)+110`.
The actual quotient chain is `11L -> p(1) -> p(2) -> p(4) -> p(8) -> p(16)`.
The first five quotients are guarded; `p(16)=176L-66` is the first exit, and all six integer terms are nonpalindromic.
The actual exit mirror difference is `76L-67`, ending in 3; another three-addition larger-guard return is impossible.
This holds after every actual preceding three-addition return by the universal rigidity theorem.
Scope: repaired FirstExit Section 5 next-exit paragraph and Renewal Section 6 three-to-three exclusion; no doubling-prefix exclusion or all-time renewal.
Code: `lean/P196/Dynamics/RepunitQuotients/NextExit/`; registry: `lean/registry.d/dynamics/repunit-quotients/next-exit/RepunitQuotientNextExit.json`; details: `reports/dynamics/repunit-quotients/next-exit-after-shortest-return.md`.
