# Reachable period20 / true-center period4 bare moving-interface exclusion

Selected exact two-body mechanism, not a fixed collar or a new cap scan. The outer tile is the first reachable 20-column strict-GF tile with verified 38-column exterior in asymmetric-multilayer-overlap-rank-20270101/temporal_cap_certificate.md. The inner tile is the residue-switching period-four bulk with its genuine eight-epoch true-center certificate in universal-growth-reset-20270102/period-four-center. The original operation and actual growth schedule are unchanged.

The constructive target was to join these two bodies by a moving seam, with the period20 stock at the outside and period4 stock at the inside, so the reachable outer cap and true center remain independently valid. Over one GF epoch the full width gains one and half-width gains one only when old W is odd. The true-center cycle restores its phase after eight epochs with four additional ordinary pairs. If an interface control cycle existed with nonnegative inward seam drift not exceeding the center advance, finite initial stock could cover its prefix losses and retain all physical ports. No such bare cycle exists.

## Exact finite locality, not a padding horizon

Let index i=0 be the old interface: use outer tile A(i) for i<0, inner tile B(i) for i>=0. Temporal phases t,phi specify A phase t and B phase t+phi mod4; a,b specify the two tile positions extrapolated to i=0, modulo20 and4 respectively. The outer tile phase0 is the actual reachable row (13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7). The inner tile phase0 is (0,9,18,9). Cyclic original G then F normalizations give their four q/r rows and all actual literal carry inlets. Their temporal recurrence is exact, not an orbit inference.

For a raw ordinary pair q_i, let l_i be its low incoming carry and h_i its high incoming carry. The original G low and high literal emitted digits are (q_i+l_i)%10 and (q_i+h_i)%10. The true new folded pair at the unchanged outside-in index i sums the low emitted digit at i and high emitted digit at i-1. The following F sums the low/high emitted digits at the same index after actual normalization.

Every q and after-G r in both periodic bodies has no two consecutive tie9 coefficients (including cyclic wrap); independently checked below. Since every strictly low/high coefficient resets the outgoing carry, the G low emitted digit can differ from its isolated inner periodic reference only at i=0,1, and the G high emitted digit from its isolated outer reference only at i=-2,-1. The one-index growth delay and the actual seam pairing therefore change the G output r relative to the original two periodic references only at i=-1,0,1. In the F normalization such a discrepancy enters otherwise periodic stock, propagates through at most one tie, then the next strict outgoing resets. Consequently the final q' agrees with the respective next-phase periodic references outside [-3,3]. This is an exact causal interval, not a limiting argument on growing widths.

The executable checker computes a conservative local window: q on [-9,8] with the two genuine cyclic carry inlets; then the actual shifted r on [-8,8]; then q' there using the genuine cyclic F inlets. Extra true stock on either side leaves these inlets unchanged by strict reset. Thus every physical seam separated from outer cap and true center by sufficiently many (e.g. two complete) valid tile periods is covered, independently of their lengths or the number of repetitions. No assertion is made for cap/center contact overlapping this local seam.

## All possible bare displacements, exact two-step obstruction

For each phase/position alignment (t,phi,a,b), suppose the new row remains a bare concatenation with seam at index d. The next-phase periodic references use the same fixed-coordinate indices, so
* whenever q'_i differs from next inner tile B'_i, necessarily i<d;
* whenever q'_i differs from next outer tile A'_i, necessarily i>=d.

Thus the allowed d are exactly the integers in the mismatch interval
    [ max{i+1 : q'_i != B'_i}, min{i : q'_i != A'_i} ].
No separate seam-shift grid is required. Across all phase and spatial overlaps of the two fixed bodies, they never coincide at two consecutive indices; this exact finite tile fact is checked by their explicit period rows. Since q' already agrees with the relevant reference outside [-3,3], every possible displacement lies in [-5,5]. The interval is therefore determined completely by the stated local window, or is empty.

The new alignment after displacement d is (t+1 mod4,phi,a+d mod20,b+d mod4). The independent exact JS checker evaluates all 4*4*20*4=1280 alignments. There are exactly **40** one-epoch bare transitions, with displacements only 0 or +1. Every one of their target mismatch intervals is empty at the next epoch. Thus there is no two-epoch path of bare mixed interfaces, let alone a self-covering closed seam cycle. This is independent of stock lengths and of any shift convention for a coincident symbol, since all allowed d in the exact mismatch interval are retained.

The excluded family has *these exact two bodies*, their genuine GF ports, no intervening defect symbols, and enough physical stock for the interface to be distinct from the cap and center. It does not exclude a localized non-bare transition packet, multiple body switches, a moving finite collar, a different outer body, or an all-time decimal Lychrel proof.

## Verification scope

[check.js](check.js) exact blob cdcbf167164d01b64ff1e80b3b59a30707179ec8 executed independently: PASS1280 states, 40 bare edges, 0 next edges, drift0/1, strict resets, maximum coincidence run1. The finite arithmetic Lean companion checks mismatch interval bounds and the universal no-two-moves implication on the exact finite phase alphabet; its connection to original widths, literal pairing and arbitrary-stock locality is the paper argument above. Strict/kernel status is recorded only if independently replayed. No existence or general impossibility claim.

The original monolithic source timed out. The replacement certifies the **same** exact finite limits, move relation, and original `all_layers` / `no_two_moves` endpoints, partitioning the 1280 exact mismatch pairs into four temporal-phase modules, each with four 80-cell tables. Each table is proved equal to the unchanged original arithmetic by kernel `decide`; the finite graph exclusion is then checked on these certified values and transferred by a universally quantified Lean lemma to the original `layerOK`. The table is not trusted input. This is an equivalent proof decomposition, not a further state scan or a changed relation.

All six exact modules passed **strict Lean 4.19.0 (6caaee842e94) and official lean4checker** (checker source e11f65c651edd58d68ba260015d2bfde5102cd7f, exit zero), with source hashes verified by `git hash-object`:

- [P20P4BareCore.lean](P20P4BareCore.lean): `003ba136b8d91aaab6fc8410a91b2015b39104fc`
- [P20P4BarePhase0.lean](P20P4BarePhase0.lean): `08b29203351dd9e492057113d57e7c0757ad0b17`
- [P20P4BarePhase1.lean](P20P4BarePhase1.lean): `0996e986dcccd67103b8053f9d0c781c2c671340`
- [P20P4BarePhase2.lean](P20P4BarePhase2.lean): `7eded3d4278bd3835f69321112c1efca8d337ae2`
- [P20P4BarePhase3.lean](P20P4BarePhase3.lean): `08fd97d2cc63038ddae6334a2e3af63ecf5d6f07`
- [P20P4BareInterface.lean](P20P4BareInterface.lean): `79300f0170703ee012e8260c6c80b9fd45d085eb`

Compile from this directory in the following order (with the specified Lean and checker binaries on PATH):

```sh
export LEAN_PATH=.
for m in P20P4BareCore P20P4BarePhase0 P20P4BarePhase1 P20P4BarePhase2 P20P4BarePhase3 P20P4BareInterface; do
  lean -t=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
  lean4checker "$m" || exit 1
done
```

Both final theorem axiom reports are exactly `[propext, Quot.sound]`. The verified finite arithmetic companion does not formalize the physical arbitrary-stock locality adapter; that remains the explicit paper derivation above. The independent JS edge-count certificate and all original scope restrictions remain unchanged. The existing independently kernel-verified inner center certificate also remains unchanged.
