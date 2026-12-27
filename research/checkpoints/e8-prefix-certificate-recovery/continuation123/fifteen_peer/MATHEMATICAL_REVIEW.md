# Independent source review: fifteen-cell phase-six residues

**Result: PASS source mathematics, exact APIs, finite certificates, dependency closure, full author Library. The source remains UNCOMPILED.**

`P196.NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound` excludes an explicitly supplied fifteen-cell phase-six residue interval alternating 2/7, starting with either residue, under the same positive `304*k` return.

## Exact public scope

```lean
theorem even_odd_fifteen_residue_two_seven_impossible
    (A B L H P Q : Nat → Nat) (d : Nat) (hd : d=2 ∨ d=7)
    (ab : ∀ i, i<=15 → A i<=18)
    (lb : ∀ i, i<=15 → L i<=1) (hb : ∀ i, i<=15 → H i<=1)
    (pb : ∀ i, i<=15 → P i<=1) (qb : ∀ i, i<=15 → Q i<=1)
    (lo : ∀ i, i<15 → L (i+1)=(A i+L i)/10)
    (hi : ∀ i, i<15 → H i=(A i+H (i+1))/10)
    (even_row : ∀ i, i<15 →
      B i=(A (i+1)+L (i+1))%10+(A i+H (i+1))%10)
    (plo : ∀ i, i<15 → P (i+1)=(B i+P i)/10)
    (qhi : ∀ i, i<15 → Q i=(B i+Q (i+1))/10)
    (odd_row : ∀ i, i<15 →
      ((B i+P i)%10+(B i+Q (i+1))%10)%9=(if i%2=0 then d else 9-d)) :
    False
```
```lean
theorem returning_phase_six_not_fifteen_residue_two_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r d : Nat) (hd : d=2 ∨ d=7) (hmargin : r+14<(R 0).length) :
    ¬(∀ i, i<15 →
      cell (fullRow k R 6) (8+r+i)%9=(if i%2=0 then d else 9-d))
```
```lean
theorem returning_long_lift_profile_parameter_ne_two_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n d : Nat) (C : Nat → Nat)
    (hmargin : r+n<(R 0).length) (hn : 15<=n)
    (profile : ∀ i, i<n →
      cell (fullRow k R 6) (8+r+i)=(if i%2=0 then d else 9-d)+9*C i) :
    d≠2 ∧ d≠7
```

## Actual coordinate contract

| State | Actual complete-row coordinate |
| --- | --- |
| `A i`, `L i`, `H i` | phase4 at `J-1+i`, `J=8+r` |
| `B i`, `P i`, `Q i` | phase5 at `J+i` |
| target residue | phase6 at `J+i` |

The phase4 coefficient range is `0<=i<=15`; the target range is `0<=i<15`. Both crops are exactly zero. The proof retains every actual forward/reverse scan. The sole spatial margin is `r+14<(R 0).length` for the direct physical theorem.

## Independent mathematical findings

### F01: Scope

The only mathematical import is accepted EightBulkLocalColumns. The full transitive project closure is exactly the same 100 records from original622; no pending profile, interval, PhaseFive, or new625 object is required.

### F02: Actual history

Both Accept suppliers use the identical k, R, positive hk, ReturningRightCaps (304*k) R. The proof never substitutes an unrelated row history.

### F03: Coordinate alignment

Set J=8+r. Phase4 coefficient/carry state i is at J-1+i; phase5 coefficient/carry state i is at J+i; the phase6 target is at J+i. The phase4 predecessor shift is necessary for the even-row formula.

### F04: Finite state coverage

The encoding has 19 coefficient values times 2^4 actual scan bits = 304 states. The lower four weighted bits occupy 0..15, so every required quotient/remainder decode is exact for arbitrary Nat a.

### F05: No omitted bit bound

All four bit bounds are supplied at every state index 0..15. They cover phase4 L/H plus phase5 P/Q; no bound is inferred merely from a name.

### F06: Arc meaning

For an adjacent pair of encoded states, the first two equalities are the actual phase4 low/high successor scans. The next two are the actual phase5 low/high successor scans. The last is the phase6 output residue.

### F07: Middle coefficient

The definition mid is exactly the even phase4 output at J+i. It is a sum of two decimal remainders, hence <=18. A separate B-bound premise is unnecessary in this new generic theorem.

### F08: Independent relation check

All 92,416 ordered pairs of 304 states were checked against a separately written tuple recurrence. The 5,776 valid scan arcs agree field-for-field, including middle coefficient, final output, residue.

### F09: Union over lift values

The final arc predicate constrains the actual output modulo9. Both allowed lifts of residue2 or7 remain included; the argument does not retain only the earlier all-one-lift case.

### F10: Exact layer certificates

All 32 explicit source layer lists match complete independent advance results. All 30 ordinary-decide statements use the proper alternating residue, correct preceding literal layer, correct succeeding literal layer.

### F11: Both starting parities

Both d=2 and d=7 have counts 304,224,184,142,108,102,86,74,73,69,57,36,29,21,5,0. Each generic proof branch follows its own 15-step chain to the exact empty list.

### F12: Membership proof

advance_mem uses a valid source-state witness inside S.any plus the target bound v<304. No reverse inclusion or undocumented reachability assumption is used.

### F13: Generic proof attachment

decode_encode at i and i+1 rewrites every component of twoEdgeArc. Reversing even_row rewrites mid to B i; the five conjuncts are exactly lo, hi, plo, qhi, odd_row.

### F14: No endpoint reset

The initial layer is every bounded state. Neither outside low carry nor outside reverse carry is set to zero; both remain the values supplied by the same actual scans.

### F15: Exact margin

r+14<width is sufficient for all fifteen phase6 cells and both interior edge calls. Phase4 has sixteen needed coefficients J-1 through J+14, all within the full row.

### F16: Right endpoint scans

The final phase5 P15/Q15 can occur at J+15, including the full-row endpoint in the tight-width case. Accepted low_bound/high_bound apply at arbitrary indices; successor recurrences are invoked only at the preceding in-range cells.

### F17: Left boundary r=0

At r=0 the phase4 starting coefficient is complete-row index7, the last fixed bulk coefficient. No free-cell replacement is made. The even edge is evaluated at index8, which satisfies the accepted positive-index margin.

### F18: Crop alignment

Accepted rightFrame/tableFrame/frame4/frame5 definitions give targetLeft.length=0 for phases4 and5. The source rfl crop facts preserve the same complete-row index across each target row.

### F19: Width supplier

The actual full-row length 8+width is obtained from the accepted eight-cell word length plus periodic_width for the same return. No independent constant-width hypothesis is invented.

### F20: Physical bounds

edge4.1 and edge5.1 supply bounded actual rows; actual low_in_le and frame_high_bound supply frame inlet bits. All nine private bridge targets exactly match the earlier genuine FiveCell API review.

### F21: Odd output orientation

The accepted odd phase5 recurrence uses lowAt at J+i and inclusive reverse carry highAt at J+i+1. The equality is mapped through modulo9 then reversed to meet the target-residue hypothesis.

### F22: Long-profile corollary

An explicit profile of length n>=15 with r+n<width supplies its first fifteen cells. Under d=2 or7, each value F+9*C has residue F. C is an arbitrary Nat function in this corollary; no undocumented carry-bit or occurrence fact is needed.

### F23: Remaining local cycles

Each of the six private closed walks for residues1,3,4,5,6,8 passes the exact alternating arc predicate with its stated initial parity. The retained SCC statistics were also checked on the same finite relation. These certify local cycles only, with no actual returning-cap witness.

### F24: Lean source contract

All three exported theorem names have fully qualified #print axioms directives after the namespace closes. Imports, core tactics, options, private names, List membership interfaces, literal arithmetic obligation ranges were inspected. No sorry/admit/custom axiom/unsafe/native_decide appears.

### F25: Compilation limit

Source inspection plus independent finite certificate verification establishes no observed Lean compilation, kernel replay, time, or memory result. Ordinary decide/elaboration remains to be checked by the authorized native gate at unchanged limits.

### F26: No global conclusion

The physical conclusion excludes one explicitly supplied fifteen-cell alternating2/7 residue interval. It neither supplies interval occurrence nor excludes every positive return. The six local cycles do not support such a global exclusion.

### F27: Cohort preservation

This review does not mutate the already fixed five-module/fifteen-endpoint cohort, accepted frozen-nine source, any intake context, or any workflow. Later use of this separate three-endpoint module requires an explicit routing decision.


## Exact authorities

- Current source: `da76c4b401f77d5aa2a80d3e2c07916b8d04ac6f`, SHA256 `ce2eb99216101af2cb0bd46711a5cec0c31fdd9a2f9b0cf9dd6b9ccc1b1e8bfc`, 29,305 bytes.
- Finite evidence: `81dd27192019a7d9ca5a11a6a22eea0bc9618541`, SHA256 `bfa21390267e7bb0dc9b1087cf6b903454d7bad0b5d623302e54ff330bfb60ae`, 63,534 bytes.
- Reused genuine FiveCell API review: `f5b0914f0a05d1746a550056385143c87e6ce460`.
- Accepted original622 map: `15acb7d1388025ec7c8ab92f17d066e2d38bf37c`.
- Author full source/evidence Page: https://chatgpt.com/space/page_9ed256d19630819193eba9cb9cef9472 .

No source correction is requested. No original artifact/log acquisition, proof execution, workflow activation, or ref update was performed.
