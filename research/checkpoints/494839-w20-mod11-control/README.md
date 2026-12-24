# W20 width23 charge-filter application controls

**COMPUTATIONAL ONLY.** The frozen constructor is not resumed. No accepted cap,
exclusion theorem, Lychrel seed, or P196 verdict is asserted.

## Frozen input 和 outcome

Producer/cursor:35434c6bac9717442ae5c30a4f0a1375dd28b376, owned by4363.
Charge table:1063d3ac4296d3b24295a47c6081e1ef5acef9f0,
research/checkpoints/494839-w20-charge/tables.json.
Coordination:issue481/8023528585; producer claim481/8023199325.

| Frozen state | All allowed values | X allowed values | Free variables | Standalone11 removals | Joint44 direct removals | Subsequent physical removals |
|---|---:|---:|---:|---:|---:|---:|
| Root | 195666 | 83111 | 24358 | 0 | 0 | 0 |
| Deepest saved cursor frame | 185822 | 78417 | 23093 | 0 | 10 | 7 |

Standalone11 checks all240 original rows, retaining every coefficient value
at both tested states. Both phase parities have zero removals.

Joint44 makes ONE pass over odd source rows t=1,3,...,239 (clock=0).
At the cursor, actual source239→target0 removes these values:

| Variable | Before mask | After mask | Removed |
|---|---:|---:|---|
| x_0_8 | 524287 | 480597 | 1,3,5,7,9,11,13,15 |
| x_0_9 | 524287 | 520189 | 1,12 |

Unchanged physical propagation then removes x_1_7=12, x_1_9 in{2,10},
和 u_0_8 in{1,3,5,9}. Total17 values/five variables, including13 X values.
Final all-value count185805, X count78404; free-variable count23093 unchanged.
Both states remain consistent. No even-row440 query was run.

Baseline whole-row propagation makes zero changes. A physical pass after a
zero-change filter is skipped. The joint result is one application pass,
not a claim of a joint fixed point or gain at every future search state.

The cursor remains103 nodes,71 failures,19 frames,next=5,UNKNOWN. Its deepest
frame contains18 existing ancestor decisions 和 its complete original domain
before selecting another alternative. Six untried alternatives of x_0_8,
{5,7,9,11,13,15}, disappear in the disposable copy. No branch was selected,
advanced, or written back. checkpoint.json is retired width11; the actual
width23 input is joined-frontier.json.

## Mapping 和 boundary audit

Original X[t][i]=23*t+i, name x_t_i, t=0..239,i=0..22.
Bit v represents coefficient v=0..18. Column order remains the original
source-list/low-normalization order. Width23 selects odd_width[t] at EVERY
phase; width parity 和 phase parity are distinct. No unknown laps are identified.

The audit checks5520 source cells,240 scalar boundary equations,
all16800 original constraints, 和 all23 true239→0 sum targets.
All copied input hashes 和 cursor counters remain unchanged.

Standalone11 uses prefix residue0, final odd_width[t], 和 transition
r_next=(r+(i even ? 1 : 10)*q)%11, sharing the selected transition between
the forward 和 backward passes.

Joint44 reuses the original76 odd physical tuples [q,l,d,lo,h,e,ho,z].
Physical left state=l+2*ho, right=lo+2*h. Product state=physical+4*residue.
The SAME tuple's q updates the residue, with all eight field masks retained.
Four physical starts/end states are initially allowed as in the old propagator;
actual boundary restrictions remain in tuple masks 和 original right_t equations.

The pre-filter audit confirms240 singleton scalar tails,120 odd pre-tail
low carries, 和120 singleton V-last digits on clock-one rows.
Since scalar(next)=2*scalarDigit(t), each retained clock-one right_t guard
forces V-last=scalarDigit(t), for moving 和 fixed edges. Thus the strip's
initially unrestricted end-state mask does not omit that boundary consequence.

The helpers are scoped to the audited small integer masks. Their bitwise
membership code is not a general untrusted-input validator; the standalone
helper's preliminary bitwise upper-bound check alone would wrap an input
such as2^32. The actual producer-domain audit rejects that value, 和 every
recorded domain is within0..524287. Recorded measured source stays unchanged.

## Lean status 和 remaining application obligation

Reuse d64b's established N228OddRowSupport.Paths API, published in
issue481/8022504958: actual_chain_path, mem_forward, mem_backward,
mem_supportedRows, retain_supported_value. No generic theorem was reproved.

The separately owned W20ScalarT240.ChargeSupport draft supplies the
standalone ordered coefficient-domain binder. Source review passed;
its complete canonical verification is tracked by the parent gate.
It is not a JavaScript serialization proof.

Joint44 needs its OWN concrete binder: an actual original odd row with its
domain membership 和 phase charge must yield the shared path
(C_j+2*H_j)+4*prefixResidue_j. One actual cell must supply both the physical
carry transition 和 source-coefficient residue transition. Then the unchanged
generic support theorem preserves every tuple field. The standalone11 theorem
does not prove this joint statement.

The JS loops, bitmask serialization, producer mapping, 和 the exact17-deletion
finite calculation still need a Lean application certificate. All measured
claims here remain computational. row239-certificate.json preserves the actual
23-cell input masks, fields, supported masks,44-state passes, 和 saved branch
metadata for that binding. No new Lean theorem is claimed in this checkpoint.

Functional controls: standalone60 finite Cartesian cases/1292 assignments;
joint60 complete normalization cases/2031 assignments/207 accepted models.
Independent source review passed for both helpers under the documented contract.

## Actual retained work 和 reproduction

Six JS files contain the actual mapping audit, helpers, drivers, 和 row239
certificate extractor. inputs/ holds the exact frozen sources, fixture, table,
cursor, 和 prior computational receipt. Every input is Git-blob/SHA256 pinned.

control-artifacts.zip preserves all23 generated result files byte-for-byte:
input/baseline/final masks, full standalone 和 joint forward/backward traces,
direct/propagated differences, mapping audit, receipts, 和 row239 certificate.
artifact-manifest.json records member lengths 和 hashes. The two receipts 和
row239 certificate are also exposed directly. Duplicate domain snapshots
remain inside the compressed archive instead of separate repository files.

Reproduce in a fresh disposable directory:

    python reproduce.py --out /tmp/p196-w20-charge-control

Only that copy becomes read-only. The wrapper runs the two controls 和
read-only certificate extraction; it never invokes a constructor search.
Timing fields may differ between runs.
