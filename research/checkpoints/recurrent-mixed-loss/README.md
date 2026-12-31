# Recurrent mixed blocks and charged loss phases

Lean 4.19.0, original decimal reverse-and-add semantics and original DFA.
This checkpoint is a 38-module delta over the verified
[alternating-high-stock-splice](../alternating-high-stock-splice) archive.
The full dependency closure has 87 modules; no unchanged source is duplicated.
No complete no-finite-DFA theorem, proof of literal 196 safety, or passing
certificate is claimed.

Verified endpoints:

- `NoRayRecurrentMixed.recurrent_mixed_or_wire`: under an original Closed,
  seed-accepting DFA without an accepted extreme ray, unbounded actual high
  population forces either cofinal genuine long opposite-nine stock or an
  arbitrarily long actual synchronized block with abundant high and low
  coefficients in every 17-age window; every block repetition is accepted.
- `ActualMixedLossChronology.actual_twentyfour_nonzero_loss`: any genuine
  24-clock protected old-zero/opposite-nine pair with the stated interior
  history has a positive full-rank loss step with nonzero successor charge
  modulo nine. Accessibility to a selected DFA timer remains unproved.
- `Recovery962ChargeBarrier.charge_barrier_exact_ports`: shared genuine
  charge-zero cut followed by a nonzero-charge shared cut forces the two
  carry bits to agree, irrespective of right suffix.
- `ActualAcceptedMixedExit.actual_accepted_mixed_exit`,
  `MatchedExitRayOrRank.matched_exit_ray_or_rank`: exact accepted physical
  mixed-exit reductions.
- `ShortMatchedPeriodicBody`: exact local period-three body obstructing a
  local-only rank argument; not a finite decimal seed or whole-word model.

Extract the base archive at commit d20ffb71f0be5eab6bfacaff1ba793344916a389
first, then this delta in the same fresh directory. Verify the source SHA-256
values in recurrent-mixed-manifest.json, compile its compileOrder using
`lean -j1 -DwarningAsError=true -DmaxRecDepth=100000 -o <module-path>.olean <module-path>.lean`
with LEAN_PATH set to the extracted root, then replay the six endpoints using
official lean4checker v4.19.0. The included replay receipt records successful
independent checks. Only propext, Classical.choice and Quot.sound are used
where needed. Delta archive SHA-256:
aab7b5ff42e5a6ab1afc4784ab71c93de2cb898f2892dc3ac62c424d210416c7.
