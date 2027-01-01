# Exact integer circulation synthesis of a contact macro

Status: conditional paper argument plus exact integer max-flow search, not Lean checked. No decimal Lychrel seed.

The tagged-contact criterion in README.md checks a concrete initial reserve vector. A stronger construction synthesizes the reserve vector rather than requiring the sampled orbit's reserves to increase. Fix the finite canonical path, including every literal contact branch and its exact small-run length, but allow every stock count to change.

For each phase and each marked stock create a node. A source stock has exactly one outgoing transport arc to its target run, carrying its nonnegative extra count. Give every surviving target node signed supply d_j=ell_j-K so flow conservation out-in=d_j implements the exact affine edge. Every short target run that becomes literal instead gets its own dead-end node with supply d_j-y_j^ref: this forces the sum of incoming stock counts to be exactly y_j^ref-d_j and thus retains the exact short run, not just its sign or approximate length. It has no outgoing arc. Unmapped new stocks have supply d_j and zero incoming flow.

For a closed path, give each final node a feedback arc to the corresponding initial node, whose flow is the synthesized initial count. Allow a surplus arc to a common sink precisely for final stock indices whose forward iterates under the macro's partial tag map never die. The sink balances total supply. No surplus is allowed for a stock whose later transport reaches a literal-contact guard.

Every feasible nonnegative integer circulation yields an actual self-cover x_T>=x_0 with surplus only on immortal tags. All canonical intermediate counts are nonnegative, and every short-stock contact has its fixed physical length. The all-time induction in README.md therefore applies. Conversely every self-cover with those exact canonical branches and exact contact lengths and with surplus only on immortal tags supplies such a circulation. This is exact for that construction class, not a claim that every safe infinite orbit has such a certificate.

Feasibility is ordinary integral network flow: super-source feeds positive supplies, negative supplies feed super-sink, and all physical arcs have nonnegative flow. Capacities can be total positive supply, since any feasible flow can have directed cycles removed and be decomposed into source-to-sink paths with total flow equal to supply. Code uses 2^50, larger than total supply on these tiny integer graphs. Integral max-flow supplies integral reserves; no rational rounding or external oracle. Candidate solutions are replayed through all exact physical contact branches and the live-cover test.

## Executed result

Build g++ -O3 -std=c++17 circulation.cpp -o circulation; run ./circulation 5 1000 800. This replays the contact scout with complete reserve synthesis for each repeated pair that crosses at least one actual tag death.

Final log:
```
trials=1000 steps=752700 controls=16014 lostTags=22906 repeatedPairs=26032 flowTest=541 flowSat=0 contactReturns=541 nondec=0 selfCovers=0 unsafe=0 maxStocks=18 maxCapWidth=1500
```

Thus 541 contact-crossing returns were actually found in the canonical paths. All 541 are infeasible even after synthesizing arbitrary initial reserves consistent with the exact fixed short-contact branches and permitting all immortal-stock surplus. The 25,491 other repeated pairs did not cross contact; this flow run did not test them. The search itself is bounded by starting family, reference width, and horizon. The obstruction is stronger than failure at the sampled reserve vector, but not a general no-go.

Next target: generate alternate literal contact paths by changing the exact depleted run lengths or relative contact times (or by permitting a periodic stock with non-unit tile), and apply the same integer circulation construction. Unlike fixed calendar synthesis, the solver is exact and polynomial for a given sequence of canonical branches. No kernel proof or unconditional existence claim.
