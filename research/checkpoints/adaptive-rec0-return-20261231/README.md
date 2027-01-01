# Adaptive rec0 return search — 2026-12-31 Pacific

**UNRESOLVED.** No decimal Lychrel witness, accepted cap or fresh Lean theorem.

## Exact acceptance route

Reuse the existing P8UniversalPump.Actual and Iteration modules, especially `actual_pair_step`, `template_add_core` and `reference_return_exists_lychrel` (code-search snapshot 286f3136def8d8ed3837faeac8484c54e0fbafdd). For phase t modulo 8, reserve q>=1 and bounded centre C, the existing checked one-step equality is

    wordStep(P(t,q,C)) = P(t+1,q-1,nextCore(t,C)).

Strip k full matching pairs of W_(t+1) tiles from the exact nextCore; retain the entire residual D. The exact word is then P(t+1,q-1+k,D). Thus the state (t,C) and signed increment k-1 define an adaptive renewal search. Every iteration uses actual carries and the true centre.

If (t,C) repeats after T>0 steps, T is divisible by 8. Summing the exact residual length recurrence |D|=|C|+40+g_t-40*k around the cycle gives 40*e=T/2, hence T=80*e, e>0. Start at reserve T; every increment is at least -1, so every source before the return has at least one reserve tile. The complete raw return is P(t,T,C) -> P(t,T+e,C), and the existing checked reference_return_exists_lychrel theorem supplies an ordinary all-time positive seed. This is conditional on an actual exact cycle; no claim that every Lychrel seed belongs to this family.

## Actual completed runs

* Independent Python: 576 one-step controls against whole-word arithmetic, all passed. 2,760 tested initial states (1,760 exhaustive phase/centre combinations of at most one mirrored pair, 1,000 pseudorandom starts), width cap 240, horizon 1000; all width exits, no cycle; longest 245.
* C++17 adaptive mutation/random search: seed 902735, 2,400 independent whole-word one-step controls passed; 20,000 trials, width cap 240, horizon 2000; no cycle. Longest 303, exit width 256, net reserve -2. This is not an exhaustive exclusion.
* Independent QF_BV encoding of original rec0 80-step equality, q5 to q6, 5-bit bounded coefficients and carry propagation through the entire true centre, exact symmetric folding and both-inlet known prefix. L=0: solver UNSAT in 0.408s (no independent proof object). L=4: UNKNOWN at 10s. L=26: UNKNOWN at 20s (17,486 assertions, 4,274 declarations). Timeout is not exclusion. No candidate to verify.
* No Lean 4.19.0 runtime in this execution environment. No fresh kernel claim. Serotine registration rejected with AGENT_LIMIT; no agent stopped or private message sent.
* The existing W20 T240 width>=23 construction lane was not rerun; the separate rec0 fixed-period census already reports L=4..25 exclusions at T80. No novelty assertion over all historical searches.

## Compact reference reproduction

Read the original phase data at `calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl`. The local source copy used in the completed runs had SHA256 fb0bc952733e4308e5e3c9a1f067f6d48eebb2f1118609afe3c3fe450e723423. Run the companion `adaptive_reference.py` from repository root. It evaluates exact whole-word normalization as an independent control, then computes the full adaptive state. A reported cycle requires exact full-reference replay and the existing Lean acceptance theorem before any success claim.

Next: target an actual positive-gain cycle rather than lifetime; alternatively use a spatial transfer graph with all 240 independent phase coordinates, both real carry exits and exact closing edge for the original scalar cap checker. A graph formulation alone is not an existence proof. The local downloadable checkpoint contains the C++ and SMT sources, exact L26 SMT-LIB input, and actual logs.
