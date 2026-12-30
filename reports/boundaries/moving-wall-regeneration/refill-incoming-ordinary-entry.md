# V3RefillIncoming: an actual ordinary entry into the refill mechanism

## Constructive result

**LEAN-VERIFIED; the unchanged public integration gate passed.** The previously published refill producer now has an explicit LEFT family satisfying its actual inlet and outer port, while its actual odd successor satisfies the inlet required by the next refill step. Both complete original junction edges are accepted, and their composition acts on ordinary decimal integers.

For phase t with t mod6=5, choose any bounded raw coefficient list P, any x with15≤x≤18, any r≤3, and q≥0. Write

```
A = U(t) ++ P ++ [x]
M = leftOdd(t,A,0)
T = leftEven(t+1,M,1,0)
S(r) = [r,0,14,1,0,12,4,15,6]
E+(d) = [d,1,8,3,1,4,10,10,13]
F(d) = [d+10,d+1,9,11,4,5]
J0 = word(A,q+1,S(r))
J1 = word(M,q+1,E+(2r+1))
J2 = word(T,q,F(2r+1))
```

Here `word(A,q,R)=A++9^q++R`; these are raw pair coefficients, bounded by18. All carries are computed by the original normalizer.

`incoming_refill_splices` proves the complete original identities

```
mwNextJ_t(J0)   = U(t+1) ++ J1 ++ V(t+1)
mwNextJ_(t+1)(J1) = U(t+2) ++ J2 ++ V(t+2)^2.
```

The first step reaches the old refill source with its required actual LEFT inlet. The second uses the published two-tile refund. This closes the incoming LEFT compatibility obligation for a nonempty parameter family, including arbitrary P; it is not merely a selected independent carry history.

## Why the actual LEFT conditions hold

For a bounded earlier list H, the new terminal calculation gives

```
leftOdd(t,H++[x],0)
 = leftOdd(t,H,1) ++ [2*(x-10)+lowCarry(t,H)].
```

With15≤x≤18, the original final coefficient forces low exit1. The displayed successor coefficient lies between10 and 17, so its low exit is also1 under either actual earlier binary carry. `producer_two_low_exits` proves both exits, with the successor low normalization allowed at any phase s.

The literal U(t) prefix supplies the outer port. The existing `P8UniversalPump.finite_phase_identities` theorem says its reverse scan resets either entering binary carry to the actual phase high carry. `producer_outer_port` applies that imported fact to the reverse scan through P++[x], then uses the original odd-port arithmetic. No new band census or table is introduced.

## Ordinary decimal identity and the budget

For outer count a≥2 and inner count k≥2, let N0 be the value of the original `MovingWall.mwtm` with J0 at phase t. It is positive. `ordinary_incoming_refill` proves that N0 and its displayed intermediate N1 are nonpalindromic, and

```
step_10(step_10(N0))
 = val_10(mwtm(B(t+2),U(t+2),J2,V(t+2),C(t+2),a,k+pC(t+1))).
```

The outer count stays a. The inner count strictly increases by pC(t+1); the first odd producer has pC(t)=1 and leaves k unchanged. These claims follow through the unchanged `mwedgeOK`, `mwedge_step`, and existing variable-inner-trim interface.

The budget is explicit: `incoming_junction_budget` proves `length(J2)+3=length(J0)`. The transition consumes one neutral coefficient while the computed LEFT prefix grows by one, and the nine-coefficient RIGHT producer becomes a six-coefficient target. The inner-tile gain therefore does not establish free repeated supply. J2 is not identified with J0 or another member of the incoming producer family.

## Novelty and attribution

`V3RefillSources.refill_predecessor_complete_splice` supplies the original RIGHT producer but leaves source low1 and its odd LEFT port as premises. `V3NineRefill` supplies the refill target, its complete two-tile splice, and ordinary single-step semantics. This result supplies one actual common LEFT family, proves its required next-phase inlet, and composes both original edges without those free boundary premises.

The source S(r), refund source E+, cap map F, terminal gauge, band resets, original checker, and ordinary soundness are all imported.

Historical task boundary (retained): The complement-buffer outside-prefix invariant and the complete internal refund-gauge classification remain separate workers' tasks; neither is rederived here.

Current correspondence: [V3RefillFibre](refill-source-fibre-and-buffer-replenishment.md) supplies the complete bounded width9 gauge classification and its conditional buffered pair. [V3SourceConnection](../../bands/three-cell-junctions/source-attainment-and-buffer-repair.md) supplies source attainment, weak-buffer repair and actual LEFT-port constructions for a different gauge representative. A persistent outside-prefix return class is still not established.

## Verification and remaining obligation

Two frozen Lean4.19.0 modules expose seven printed endpoints. Both compiled and passed fresh official `lean4checker` replay under one pinned CPU,8GiB address space, and 1200-second CPU/wall limits. Only propext, Classical.choice, and Quot.sound occur. One elaboration failure in each new module is retained separately. Sixteen missing unchanged public dependency objects were built into a private cache; existing objects were reused, and no old independent replay was repeated.

No solver, numerical-input change, frozen-checkpoint edit, public-source edit, or horizon measurement occurred.

Historical proposed continuation (retained): A repeating construction still needs a later physically compatible transition that restores the producer class and its consumed junction budget. Decimal Lychrel existence and 196 remain unresolved.

Current status: [V3RefillReturn](../../bands/three-cell-junctions/terminal-thirteen-return-obstruction.md) proves `no_incoming_return_any_cuts`, excluding regeneration of this exact terminal13 incoming family through an original phase4 splice from any bounded source, even with arbitrary natural outer and inner cuts. The positive two-step construction remains valid. Other internal gauges and different actual constructions remain outside that exclusion.

The unchanged `python3 tools/verify.py --changed e87a9a061f41d30d81d670d1065cd27bac39a85b` gate passed both builds, both fresh official kernel replays, and all seven endpoint axiom audits: 86.112932 seconds wall time, 74.686882 CPU seconds, and 557940 KiB peak child memory. Subsequent upstream V3SourceConnection additions were retained; package and existing dependency files were unchanged.
