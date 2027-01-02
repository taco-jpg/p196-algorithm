# T14 actual head role, stationary temporal moving-terminal test

Specific real local head waveform GFGFGFF repeated twice (six growths, three folded columns added), with exact five-column temporal cycle A=[16,16,9,9,10] to B=[16,16,0,18,3] and back. All fourteen rows are in the source. At phase6 required incoming high at cut5 guarantees an actual finite row has a high; phase12 needs a high elsewhere. No fixed terminal-cap width sweep.

Exact source `c0dd1962bd771b3f9fad259dd57ed22d551bad70`; replay:

`python3 T14_terminal.py ../anti-overlap-parity-alias/parity_alias.py`

Exact provider283dbe6a205a32a63682e514cb88746206ac6c91. The compiler generates all 64 temporal cut ports consistent with the known head rows. Ordinary-column graph enforces actual l/h arithmetic, growth pending digit, q_T=q_0. Backward 19-bit support prunes only temporal paths unable to close. Prefix traversal allows arbitrary finite stationary spatial paths; terminal macro blocks enforce actual even matched carry, odd center carry, birth by pending+center digit, three actual new columns per macro and exact moving-center recurrence. Safety witness mask is tracked, but does not prune ordinary prefix transitions; it only starts terminal search after a stationary phase12 high witness.

## Independent complete result

Independent controller exact SHA verification and Python exit0:

- Reachable prefix vertices112, including64 distinct initial cut states.
- Terminal vertices0, terminal expanded0.
- Edges48, branch work89764.
- COMPLETE no stationary T14 terminal cycle with the specified head5 and stationary phase12 high witness; no resource cap.

Stronger combinatorial consequence (analytic): all reachable prefix nonroots require a discovery edge, and 112−64=48 exactly exhausts the edge count. There is no surplus edge, hence no cycle in this reachable ordinary prefix graph. This is independent of phase12 safety mask because prefix transitions were never filtered on mask. An infinite growing stationary temporal spatial body with these fixed head5 profiles would require arbitrarily many columns, contradicting the finite acyclic reachable graph. Therefore this specific stationary temporal head-role architecture is excluded regardless of true center or parity.

Scope: the fixed exact head5 temporal waveform and stationary temporal columns, not arbitrary head5 variants, nonstationary body/phase roles, or other calendars. No cap increment, extra period scan, or Lychrel existence claim.
