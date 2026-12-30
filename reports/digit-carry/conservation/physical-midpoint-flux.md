# Physical midpoint flux and the rec2 central-return constraint

**LEAN-VERIFIED.** Source: `reports/boundaries/centre-flux/centre-boundary-flux.md`, including the all-base physical midpoint law and its decimal rec2 necessary return condition. The formalization uses11 modules and52 registered endpoints under `lean/P196/DigitCarry/Flux/CentreBoundaryFlux/`.

## 1. Exact ordinary one-step theorem

`ordinary_step_flux` starts with a canonical base-b digit word D, with b>=2. It forms the literal symmetric pair word P, computes all schoolbook carries by `norm`, obtains the actual next ordinary digit word, and forms its pair word Q. Thus neither a column recurrence nor independent carry variables are public premises.

Write n=|P|, h=ceil(n/2), R=h−1 and g for the terminal carry. For every fixed cut2<=L<R, define

\[
 C(P,L)=\sum_{i=L}^{h-1}b^iP_i,\qquad M=b^2-1.
\]

The endpoint proves

\[
 C(Q,L)\equiv A_g C(P,L)+X_L+Z\pmod M,
 \qquad A_0=2,\quad A_1=b+1.
\]

`lower_boundary_source` identifies X with the source's literal descending carries d_i=c_{n−1−i}:

| Actual overflow | Lower-boundary source |
|---|---|
| g=0 | b^L(c_L−b d_{L−1}) |
| g=1 | b^L(P_{L−1}+c_L−b d_{L−2}) |

`midpointBoundary` and the physical flux theorems use all four actual midpoint cases:

| Actual input length and overflow | Midpoint source Z |
|---|---|
| n even, g=0 | b^R(1−b)c_h |
| n odd, g=0 | b^R(c_R−b c_{R+1}) |
| n even, g=1 | b^R b O_h |
| n odd, g=1 | b^R(−b P_R+(1−b)c_h) |

For even n with overflow, the next row has a new central coefficient. `even_new_midpoint` proves it is2O_h, and `even_output_midpoint` derives O_h from the actual normalization. These identities close the changed-width case rather than treating the centre as an arbitrary boundary symbol.

`physical_central_mod9` reduces Z to exactly the paper's decimal central source z: zero; c_R−c_{R+1}; O_h; or −P_R, in the same four cases. `ordinary_decimal_trace` iterates this on canonical digits of an arbitrary ordinary decimal orbit.

## 2. Actual finite exterior carries

The concrete rec2 source has p=8, nB=11, m=48 and clock1,0,1,0,1,0,1,0. These are the data loaded by the source executable `calculation/digit-carry/physical-carry-invariants/source-flux/boundary_flux_check.py` from `calculation/boundaries/periodic-lattice-centres/data/lat2.txt`. The eight coefficient rows and cyclic carries are reused from the already verified SpatialWeightsMod198 package.

The final `Rec2Exterior P t L` premise contains only actual coefficient equalities: L>=13, the outer coefficient is17 at even phases and8 at odd phases, and every cell11<=i<L agrees with rec2 phase t modulo8 at spatial index i−11 modulo48. It places no restriction on centre width or centre coefficients, and it assumes no carries or congruences.

The ascending carry is identified by an actual nonnine reset at cell11 and deterministic propagation to the cut. A separate single-row helper, `Rec2Window`, allows a three-cell right lookahead to recover both carry streams, but that stronger premise is **not used by the final returned-orbit theorem**.

Instead, `Successor.lean` recovers the needed descending carry from the actual next coefficient row. The actual no-overflow pair recurrence gives

\[
 d_i\equiv P'_i-c_i\pmod2,
\]

and the actual overflow recurrence gives

\[
 d_{i-1}\equiv P'_i-P_i-P_{i-1}-c_i\pmod2.
\]

All these carries are binary. The checked rec2 successor has the same residue, so equality follows. Applying this at i=L−1 uses only cells strictly below the cut in the current and next row. `actual_orbit_exterior_source` therefore derives the actual lower-boundary source from exterior agreement at adjacent ordinary times, with no lookahead into the centre.

The finite source certificate checks every one of the48 spatial residues for24 steps. The exact concatenation identity `exterior_accum_shift` extends this to every24-step multiple, hence to every192k-step lap. `actual_exterior_laps` transports the result to the actual ordinary carry source. The finite check is a complete residue certificate for an unbounded theorem, rather than a fixed orbit horizon.

## 3. Literal returned suffix and derived return time

`CentreReturn P Q t r L k` describes exact coefficient-word insertion. The final lower half is longer by48k cells. The inserted prefix consists of the specified rotated rec2 row, and every coefficient of the old central suffix occurs unchanged after that prefix. `returned_charge` derives C(Q,L)=C(P,L) modulo99 from this literal equality, the zero charge of every rotated48-cell rec2 block, and10^(48k)=1 modulo99. Charge return is not assumed.

`Rec2OrbitReturn seed L T k` describes a positive ordinary return at an initially unspecified time T. Its hypotheses are phase closure T modulo8=0, literal exterior agreement at every time0 through T, the fixed cut preceding the actual midpoint at each step, and the literal returned suffix just described.

The actual outer17/8 coefficients force the terminal carry to alternate1,0. Consequently every two ordinary steps add exactly one digit. Combining this actual length growth with phase closure and insertion of48k half-word cells proves

\[
 T=192k,\qquad k>0.
\]

This is `rec2_return_time`; neither the duration nor a width recurrence is assumed by the final public theorem.

## 4. Complete necessary condition

Let S be the weighted accumulation of all physical lower-boundary and midpoint sources, with successive multipliers11,2,11,2,... . `ordinary_rec2_trace` derives that recurrence directly from the ordinary one-step theorem. `alternating_factor192_laps` proves that its total multiplier is55 modulo99 for every positive k.

`rec2_central_constraint` concludes all of the following from `Rec2OrbitReturn`:

\[
 T=192k,\qquad k>0,\qquad S\equiv-54C(P_0,L)\pmod{99},
\]

and

\[
 9\mid\sum_{t=0}^{T-1}2^{T-1-t}z_t.
\]

Here every z_t is the four-case expression in the actual central output digit or actual carries. `weightedFlux_eq_sum` proves the displayed explicit sum is exactly the recursive accumulator. `returned_total_boundary_mod9` separately records S=0 modulo9. No time, centre-width, or inserted-period bound is imposed.

## 5. Scope and verification

The all-base law and the rec2 necessary condition are converted. The source's auxiliary90,000 random controls are not theorem claims and are not used by these proofs. The rec2 theorem concerns the concrete source phase-zero alignment nB=11 and all of its spatial cut residues; the final theorem does not assume a three-cell right-lookahead window.

These results do not assert existence of a returned template, rule out a centre width, construct an all-time orbit, or prove decimal Lychrel existence. They prove the exact necessary compatibility law stated in the source.

All11 modules compile with Lean4.19.0 under the repository budget. All11 also passed local independent lean4checker replay, and the52 registered endpoint axiom prints use only the permitted standard axioms. A separate read-only semantic review of all11 modules passed, including the successor-row carry bridge and final public scope. Repository-wide isolated replay and publication are handled by the parent integration workflow.
