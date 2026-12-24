# Candidate scalar-rotation transport for the exact W20/T240 cap problem

## Status

The full physical transport is **UNPROVED**. No new cap, cycle, ordinary decimal witness, or P196 verdict is claimed.

`GaugeDraft.lean` compiles with Lean 4.19.0 和 passes official lean4checker replay. Its established facts only identify rotation zero with the unchanged T240 checker 和 account for the new row length. The central obligations `EdgeTransport 142 1` 和 `EdgeTransport 62 5` are **definitions of propositions**, not asserted theorems. There are no proof placeholders or additional axioms.

The independent Python control enumerated every source of widths 1 和 2 over coefficients 0..18, every time t<240, every scalar rotation r<6, 和 both proposed transforms. It found 75,573 accepted source edges 和 checked 151,146 transformed edges without failure. This is finite computational evidence for the proposed physical implication, not an arbitrary-width proof or a cyclic search.

## Existing results reused

- `T240Spec.lean` at branch commit a351479a348b329da35aec31b55f87ca101a9594 defines the actual fixed W20 frame, clock 1,0, advance mask 1,0,0,0, both normalized carry exits, 和 complete 239-to-0 closure.
- The coefficient complement glides are old results, recorded in `K1Finite/K1Twist.lean` 和 `reports/Agent14ParityFlip.md`. The relevant orientation is
  `18 - W[(t+6)%8][j] = W[t%8][(j+5)%20]`.
  The other glide has temporal shift 2 和 spatial shift 15. These were not reproved as new results.
- `P196.PaperCarryCentralizer.norm_complement` in `PaperCarryCentralizer/Words.lean` already proves the all-length normalization identity: coefficient complement 18-x, incoming carry complement 1-c, normalized digit complement 9-d, 和 outgoing carry complement 1-cout.
- `V3ComplementBuffer/Transport.lean` is a relevant example of reusing that normalizer theorem while retaining actual ports. Its W20/V3 correlated dual-cap construction is different from the present scalar rotation proposal.
- Existing Agent14 parity-flip tables alone do not establish the cap transport below. Their physical alignment bridge is explicitly incomplete in the repository's statement-level audit.

## Exact problem 和 transformation

Let `s_r(t)=[8,16,14,10,2,4][(t+r)%6]`, `q(t)=ceil(t/4)=(t+3)/4`, `g(t)=1` at even t, 和 `a(t)=1` at t=0 modulo 4. The original predicate uses rotation r=0.

Set d(t)=1 when t=0 or 3 modulo 4, 和 d(t)=0 otherwise. Write `comp(J)=map (18-·) J`.

For a source rotation r, target rotation r'=(r+1)%6, 和 u=(t+142)%240, propose

```text
K_t =
  [W_t(q(t))] ++ comp(J_u)          if d(t)=1,
  comp(J_u) ++ [s_r'(t)]           if d(t)=0.
```

Every row has width W+1. The source 和 target of the new edge are transformed at t 和 (t+1)%240 respectively. No source coefficient is removed, 和 no adjacent low carry is assumed fixed. In particular, the even-phase low-carry defects identified in the scalar-tail review remain present.

For rotation 0 this maps an 8-start cap to a 16-start cap. A second proposal uses time shift 62 和 target rotation (r+5)%6; at source rotation 1 it maps 16-start to 8-start, again with width increased by one.

The general target `EdgeTransport shift delta` in Lean includes every original coefficient bound, both actual normalized exits, the physical left guard, the physical right guard, 和 literal next-row equality. Thus proving it cannot silently replace physical inward carries by arbitrary bits.

## Cut 和 scalar arithmetic

In unrolled time, the 142 shift satisfies

```text
q(t+142)+5-40-q(t)=d(t).
```

The subtracted 40 is two full spatial W20 periods. At the 240 wrap, the source cut advances 60=3*20, which is another whole spatial period; the row index is reduced modulo 240 but the actual unrolled cut is used in the derivation.

The scalar identity is

```text
18-s_r(t+142)=s_((r+1)%6)(t).
```

For shift 62, replace 40 by 20 和 replace rotation increment 1 by 5. The same d(t) occurs.

The advance schedules differ by

```text
d(t+1)-d(t)=a(t+142)-a(t).
```

The phase-dependent left padding therefore restores the original fixed advance mask. Complementing 和 time shifting without this padding would change the mask from 1000 to 0010. Appending the complementary amount 1-d(t) of uniform scalar keeps the total cap width constant. This avoids the invalid shortcut of peeling a scalar tail whose even-phase low inlet may differ from the scalar carry.

## Missing arbitrary-width proof: four edge cases

Use the original low normalized digits U, high normalized digits H (in coefficient order), scalar digit z, 和 scalar carry c. The known normalizer complement theorem supplies 9-U, 9-H, 和 complemented actual exits. The finite W20 glide still needs to be connected to both actual periodic carry tables at the selected cuts. The scalar is nonneutral, so normalizing one appended scalar at its own carry returns the same carry 和 its prescribed digit.

### New phase 0 modulo 4

The old edge is phase 2: overflow, no advance. The new source prepends one W20 coefficient; the new target appends one scalar. The new first raw output is the required left lattice guard. Its high digit adjacent to the complementary cap is 9 minus the old left predecessor high digit. Dropping the first new output therefore leaves the complement of every old target coefficient. The new last output is the complement of the old terminal output, hence the prescribed new scalar. Both physical carry exits must be transported through the prepended coefficient.

### New phase 1 modulo 4

The old edge is phase 3: no overflow, no advance. Both new rows append one scalar. The complementary cap digits pair to the complementary old target. The extra scalar pairs with itself to the next scalar, 和 the terminal guard repeats that same scalar. Appending the scalar preserves both actual scalar-side carries.

### New phase 2 modulo 4

The old edge is phase 0: overflow, advance. The new source appends one scalar; the new target prepends one W20 coefficient. The old left guard, after complement, becomes the first retained new lattice coefficient. The rest of the new output is the complement of the old dropped-window target, including its terminal output. The appended scalar supplies the new fixed terminal guard. This is the main moving-window bookkeeping case.

### New phase 3 modulo 4

The old edge is phase 1: no overflow, no advance. Both new rows prepend one W20 coefficient. The known bulk output advances that coefficient to its next value; all remaining output coefficients are complemented old outputs. The scalar guard is automatic from the six-cycle.

These cases suggest a direct list proof with normalization append/cons identities 和 the published complement theorem. No scalar-tail necessity theorem is needed for this transformation, because the construction only adds cells.

## Scope if the proof is completed

It would identify existence over **arbitrary finite width** between the two scalar rotation classes. It would not identify the width-23 predicates: a width-23 cap in one class gives a width-24 cap in the other. A speculative same-width second-rotation query therefore must not be described as either proved redundant or proved independent from this draft.

The elementary temporal shift by 80 already preserves the W20 frame/clock/advance schedule 和 shifts the scalar rotation by 2. The complement-padding transport would connect the remaining parity classes. It supplies no accepted cap.

## Reproduction 和 source-bound evidence

- Run `python3 local_edge_controls.py` in this directory for the finite controls. It invokes no solver 和 performs no cyclic search.
- The canonical dependency is `../4363-w20-t240/T240Spec.lean` in this checkpoint's parent commit. Copy that unchanged source 和 `GaugeDraft.lean` to a fresh private build directory, compile `T240Spec.olean` there, then compile `GaugeDraft.lean` with that directory in `LEAN_PATH`. Use pinned Lean 4.19.0, one thread, 8 GiB, 和 a 1200-second CPU limit. The exact source/object hashes used for the recorded check are retained in the verification receipt.
- Run official `lean4checker GaugeDraft` on that exact object. Do not interpret a successful check of the proposition definitions as a proof of the propositions.
- Exact hashes 和 logs are in `GAUGE_DEFINITIONS_VERIFICATION.json`, `gauge-build.log`, `gauge-replay.log`, 和 `LOCAL_EDGE_CONTROLS.json`.

No original T72 process, old lock, solver cursor, or verified main source was changed by this work.
