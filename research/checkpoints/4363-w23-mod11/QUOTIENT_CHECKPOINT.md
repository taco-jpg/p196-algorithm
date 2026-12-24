# Whole-row quotient alternative for the W23 charge supplement

Status: prepared, controlled, not activated. The mathematical interface is
Lean-verified; the Python encoding remains an untrusted candidate generator.

The exact accepted endpoint
`W20ScalarT240.ChargeQuotient.caps_charge_quotient` supplies, for every
original `capsB 23 rows = true` 和 every `t < 240`, a `k : Fin 38` such that
`E + 198 = O + 11*k.val + oddWidthCharges[t]`.
Here E sums positions0,2,...,22 和 O sums positions1,3,...,21 of the SAME
actual row. `splitCharge_alt`, `splitCharge_bounds`, 和
`bounded_quotient_iff` prove the orientation, bounds 和 exact congruence
equivalence. Source21322d16478d92d0d020f2af327386176703c3aa passed one fresh
official replay 和 four endpoint audits in run51541372816/job159290866317.
The exact receipt is copied as `verified-quotient-receipt.json`;
`quotient-lean-basis.json` binds source, receipt 和 encoder bytes.

## Representation

Each row uses its original23 coefficient bit vectors, balanced ordinary
addition for E 和 O, 和 six fresh bits for k. The multiple11*k is exactly
k+2*k+8*k using shifts of those SAME six bits. All arithmetic uses the
unchanged pinned `Bits.add`, with10 output bits 和 an explicitly false
carry-out at every addition. No new comparator, modular circuit, generic
mass proof, or arithmetic algorithm is introduced.

The source bounds are E≤216, O≤198, q≤10 和 the encoded k≤63.
Thus E+198≤414 和 O+11*k+q≤901;10 bits preserve the full equation.
The9-bit bound on the left cannot justify truncating the right.
Equality itself excludes k≥38. All240 quotient vectors are independent.
The full240 literal charge table is used without an80- or120-row
identification.

| Quantity | Original retained query | Residue-fold supplement | Quotient supplement |
|---|---:|---:|---:|
| Additional clauses | 0 | 956,952 | 428,954 |
| Additional variables | 0 | 240,189 | 98,169 |
| Maximum variable | 306,606 | 546,795 | 404,775 |
| Total clauses if appended | 1,181,020 | 2,137,972 | 1,609,974 |

The quotient alternative uses55.175% fewer supplementary clauses than the
saved residue-fold baseline. Its additional clauses are36.321% of the
unchanged base count. No runtime improvement is claimed.

Both variants deliberately allocate above the SAME original maximum.
They are alternatives, 和 must not be appended together with their current
overlapping auxiliary numbers. Neither variant has been injected.

## Exact artifacts 和 controls

Generator `quotient_supplement.py` SHA256:
`2f93b82b4ee191e7284a2b426be98a9907afcba2fde1afe15e9fdef6b37b8378`.

Actual `quotient-prepared/phasecharge-quotient-extra.cnf` SHA256:
`0117f02071b713d1fd50e33428820b43e9ecc53e96da924d29eecc3a5a2f497a`.
Its10,025,982 bytes are preserved in `phasecharge-quotient-preparation.zip`.
All original CNF/model/mapping hashes matched before 和 after generation.
The original34 completed-prefix blockers remain in the unchanged base;
this preparation does not interpret or replay native solver state.

`control_quotient.py` passed12,887 fixed-input unit-propagation controls:
1,503 consistent 和11,384 contradictory cases. The independent integer
oracle covers every six-bit k in the11*k circuit, all five-bit adder pairs,
overflow boundaries, all64 k values 和 all11 q values at bounded E/O
corners, all23 spatial positions, dense bounded rows at every phase target,
wrong quotient bits, 和 signed-literal aliases across a whole row.
No SAT search is used.

The independent stream audit reports428,954 clauses,0 empty clauses,
98,169 fresh variables in306607..404775,1,440 distinct quotient variables
across240 vectors, 和24,227 referenced old X-bit/constant IDs. Every
original-ID reference belongs to the frozen X mapping or literal1.
The original literal table, all240 row IDs 和 all input hashes are retained.

The generator's original preparation receipt records the then-pending
formalization status. The separate accepted-basis record corrects that
historical status without changing the executed source, emitted clauses,
or control results. These checks do not constitute a formal correctness
proof of the Python encoder, a cap witness, a refutation, or a P196 decision.

The baseline remains frozen at e1ce3fe0dfb68eec59bddd56492d606edd7982af.
Coordination stays in issue481/8025506522; root owns the Lean interface 和
the constructor owns any future recovery/application decision.
