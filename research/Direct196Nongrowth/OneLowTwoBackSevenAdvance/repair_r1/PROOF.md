# SevenAdvance R1: isolate the failed arithmetic context

The actual first original compile failed after 607.1461741979992 seconds under the unchanged 8 GiB, 1200-second and one-thread profile. Its log records deterministic 4,000,000-heartbeat timeouts at the remainder proof at line409, the following T-bound at line411, and the small-point declaration at line359. The later unknown identifier and unsolved downstream goal follow the unavailable small-point declaration. No object, replay, audit or acceptance credit was produced. The exact original source, full log, stage receipt and result are retained under history/.

## Exact source change

Two private helpers isolate only the existing arithmetic. `upper_eleven_back_one_pair` has four Nat variables. From x<=11, two inward carry bounds, two reflected quotient-one equations and y=x%10+(x+eta)%10, it returns x=y=9 and eta=theta=1. The non-nine branch has 10<=x<=11 and x+eta<=12, hence y<=3, contradicting the reflected y quotient-one equation. The wrapper `upper_eleven_small_scalar` applies that result to the original R/Q emission equations: R=0 and Q=phi<=1.

The public point still derives exactly the same admissibility, actual carry bounds, reflected equations and emission equations. It passes those existing facts directly to the helper. No actual carry premise or selected-index premise is changed. The large row definitions are no longer in the arithmetic helper's local context.

All four complete public types (15/14/26/32 arguments), the entire full4 audit, all existing predicate definitions, imports, namespace and options remain byte-exact. All other existing declaration bodies remain exact. The entire source transforms and reverses through the two replacements in SOURCE_REPAIR.json. `make_points.py` reproduces the same explicit point-adapter history plus this one proof-tail replacement; `build_source.py` includes the new private helper fragment before the small point.

## Status

This is a source-only R1 candidate. Data checks and exact reproduction do not establish Lean compilation or repaired runtime. No resources are increased. Root owns any fresh original execution, independent admission and publication. The original failure remains a failure; its earlier source review is not native acceptance. No new scalar table or assignment search is introduced.
