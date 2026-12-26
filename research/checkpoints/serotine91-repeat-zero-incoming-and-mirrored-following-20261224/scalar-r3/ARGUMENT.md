# Scalar NineRows R3 proof architecture

The complete public theorem following_nine_rows, its proof, NineRows, all earlier arithmetic helpers and the 1,954-byte expanded audit remain exact. Only the private classification implementation is replaced.

The original x/eta pairs give the six explicit t/dt pairs (4,0), (5,0), (6,0), (7,0), (8,0), (9,1). The dispatcher substitutes the defining equations, then calls six isolated proofs. Each proof splits the original theta/phi bit cuts and applies the unchanged three-variable value_of_add_eq helper to a closed addition equation. Numeric quotients have closed numeral inputs after substitution.

The nine surviving branches use explicit Or.inl/Or.inr paths and seven reflexive equalities. Four small lemmas exclude q<=3, q in {7,8}, q in {10,11,12}, and q>=16 using only the original allowed-q cover. The other excluded cuts contradict the original T-back or R-back balance. Six uses of decide prove only closed small-numeral inequalities; none decides NineRows or an open symbolic goal.

The private unused binder hrbound is alpha-renamed _hrbound. Its premise remains in place; the public binder and public proof call remain byte-exact. CASE_TRACE.json cross-checks only the existing 24 proof branches, with nine survivors and fifteen excluded cuts. This is not a new occurrence or complete-word realization claim.

R3 is a proposed proof-architecture repair after an unlocalized memory failure. The original panic contains no declaration position, so the classifier is not claimed to be the observed failure location. Compilation and performance remain unverified. There is no new import, axiom, sorry, native run, replay, provider acquisition, workflow action or ref mutation. The unchanged policy is one thread, warning-as-error, 4,000,000 heartbeats, 8 GiB memory and 1,200 CPU/wall seconds.

Full histories retain R0 run 51898797312 (417.927899204-second heartbeat timeout), R1 run 51903096082 (359.35025857-second memory panic), the separate preparation-only metadata-placement failure, and R2 run 51909382398 (240.56886520400002-second memory panic). Neither OOM has a declaration position or object; no replay/audit/physical-consumer stage began. R2's PREPARED_ONLY zero is the earlier snapshot; its actual new native count is one. No original provider endpoint was reacquired.
