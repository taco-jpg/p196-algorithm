# Complete physical paired-source closure theorem

## Source and exact scope

This package converts the complete mathematical proof in [Agent3PairSourceClosure](../../boundaries/centre-flux/pair-source-closure.md), including its finite rec2 arithmetic and the all-width extension. The original computational reference is `calculation/digit-carry/physical-carry-invariants/source-flux/pair_source_closure.py`; the literal rec2 data and cyclic carries are imported from the already verified `PaperCentreBoundaryFlux` and `PaperSpatialWeightsMod198` packages.

There are eight modules and 40 registered endpoints. The main actual-orbit conclusion is the source's necessary restriction

\[
 D_0\not\equiv8\pmod {11}
\]

for every genuine returned rec2 centre whose initial ordinary digit length is \(400+o+96r\), with \(o=1\) or \(3\). The period, central width, spatial cut and number of laps have no finite cap. The existing literal `Rec2OrbitReturn` predicate fixes the source alignment: period eight, spatial period 48, exterior origin 11, and phase zero at the initial time. It contains the actual coefficient agreement, returned central suffix and inserted lattice periods. It does not assume carry agreement, an arithmetic charge return, the duration \(192k\), or the desired defect restriction.

The package also proves the exact 99/90 cardinality result for the explicitly defined **source-only relaxation**. These are counts of relaxed source residues. They do not count actual centres or certify realization of any allowed defect residue.

## Statement map

All theorem names below are in `PaperPairSourceClosure`.

| Source claim | Lean endpoints |
| --- | --- |
| Exact even and odd outer alphabets, with counts10 and20 | `even_alphabet_parameters`, `odd_alphabet_parameters`, `alphabet_counts` |
| Both alphabets cover all residues modulo9; odd alphabet covers all modulo11 | `alphabet_covers_mod9`, `odd_alphabet_covers_mod11`, `even_alphabet_mod11` |
| Actual correlated midpoint formulas within a pair | `physical_even_pair`, `physical_odd_pair`, `ordinary_odd_middle`, `ordinary_pair_alphabet` |
| Complete residue fibers after at least two pairs | `sourceStep_exact`, `relaxed_exact`, `relaxed_list`, `relaxed_count` |
| All positive rec2 laps have exactly99 or90 relaxed residues | `rec2_relaxed_count`, `rec2_even_all_residues` |
| Exact physical exterior source, with decimal weight retained | `exact_exterior_source_next`, `ordinary_exterior_source_exact` |
| Every actual ordinary trace lies in the relaxation | `ordinary_pair_transfer`, `ordinary_source_relaxed`, `returned_source_relaxed` |
| Finite rec2 arithmetic lifted to every cut and width | `local_source_balance`, `obstruction_cut_invariant`, `obstruction_upper_laps`, `rec2_obstruction_constant`, `last_pair_defect_constant` |
| Literal weighted defect and cut independence | `defect_as_window`, `defect_cut_independent` |
| Actual returned-centre defect exclusion | `rec2_defect_exclusion`, `rec2_source_classification`, `ordinary_return_defect_exclusion` |

## Actual midpoint correlations

`Physical.lean` uses the actual schoolbook normalizer, its actual binary carries, and the actual paired successor word. It retains the decimal power multiplying the midpoint source.

For an even-start pair, overflow creates an odd-length word whose middle coefficient is twice the first step's actual central output digit \(d\). If \(u\) is the incoming carry at that new midpoint, its outgoing carry is exactly \([d\ge5]\). The normalized paired contribution is

\[
 V=2d+u-10[d\ge5].
\]

The proof establishes more than a range bound: this expression equals the next step's actual emitted midpoint digit. Consequently it belongs to \(\{0,\ldots,9\}\). Both carry values and both digit bounds are derived from normalization.

For an odd-start pair, `ordinary_odd_middle` derives the actual old middle coefficient \(2k\) from canonical ordinary digits. Its outgoing carry is \([k\ge5]\), independently of the incoming bit. The following even midpoint has its genuine outgoing bit \(v\), giving

\[
 V=-40k-18[k\ge5]-9v\pmod {99}.
\]

The 20 resulting residues are distinct. The alphabet definitions quantify the free parameters of this outer relaxation only; they do not state that every parameter choice extends to an ordinary orbit. `ordinary_pair_alphabet` proves that every genuine pair lies in the appropriate alphabet.

## Exact unbounded relaxation

`sourceStep` explicitly filters the 99 canonical residues by the transition

\[
 z\equiv22s+a+10^h v\pmod {99},
\]

where \(s\) lies in the preceding set, \(v\) lies in the selected physical outer alphabet, and \(a\) is the fixed exterior contribution. `relaxed` starts at the singleton zero and iterates this definition. All lists are proved duplicate-free.

Both alphabets project onto every residue modulo9, so the first step gives full modulo9 coverage. For each subsequent step, the previous set can supply the needed modulo9 residue because22 is invertible modulo9. Modulo11 the previous contribution vanishes, so the last pair's alphabet determines the entire restriction. Decimal powers are proved invertible modulo99; no coprimality assumption is supplied.

The proof establishes an exact list identity. After at least two pairs, an odd-start final alphabet gives the entire canonical residue list. An even-start final alphabet gives precisely that list with the one class

\[
 z\equiv a-10^h\pmod {11}
\]

removed. Each class contains nine canonical residues, giving cardinalities99 and90. The result permits arbitrary parity, exponent and exterior-source sequences. Specializing to the actual rec2 schedule derives the source's counts for every \(96k\) pairs, \(k>0\), including every initial lattice-length translation.

`Orbit.lean` then supplies the physical bridge. It derives the two-step charge law from the actual one-step flux theorem, derives the current parity and exponent from actual digit-length growth, and proves that

\[
 Q_{2n}-22^n Q_0\pmod {99}
\]

belongs to the literal relaxed set for every ordinary trace with the stated exterior. Thus no recurrence certificate or independently selected carries are substituted for the source's ordinary trajectories.

## Exact rec2 source and arithmetic

The full exterior source is proved as an integer equality

\[
 X_t(L)=10^L\,\mathrm{exteriorSource}(t,L-11).
\]

The existing modulo9 theorem alone would be insufficient for the modulo11 conclusion. `Exterior.lean` instead recovers the actual descending carry from the current and next coefficient rows modulo2; both candidates are binary, so congruence gives equality. This proves the full source with no assumed carry agreement or right-lookahead beyond the frozen cut. The source's own four-cell separation hypothesis is sufficient; the formal endpoint uses the already verified `Rec2OrbitReturn` cut conditions and actual successive exterior agreement.

Let \(E(r)=2X_6(r)/10^L+X_7(r)/10^L\). The finite arithmetic is reorganized into 48 exact local balances,

\[
 10E(r+1)-E(r)+W_0(r)\equiv0\pmod {11},
\]

and two seed evaluations at cut13 and initial half-length201 or202. These finite propositions are reduced by the Lean kernel against the imported literal rec2 arrays. The local balances prove invariance under moving the cut one position, for every cut at least13. The previously verified zero charge of every 48-cell period proves invariance under increasing the initial half-length by48. This yields the exact source constant8 for all cuts and both half-length families \(201+e+48r\), \(e<2\), without repeating a bounded width experiment.

`last_pair_defect_constant` exposes the paper's final arithmetic identity with the actual final-pair exponent. Its proof uses \(10^{h_*}\equiv-10^{h_0}\pmod {11}\), derived from \(h_*+1=h_0+48k\).

## Actual returned-centre exclusion

For a genuine return, the frozen physical length theorem derives \(T=192k\) and \(k>0\). At an initially odd length in the stated classes, the final pair starts at even length. Its actual midpoint alphabet therefore excludes the single modulo11 class above. Literal insertion of48k lattice cells and retention of the old central suffix derive the charge return \(Q_T\equiv Q_0\); it is not an added hypothesis.

Combining that actual excluded class with the exact rec2 arithmetic gives \(D_0\not\equiv8\). `defect_as_window` identifies the formal difference of charges with the source's literal weighted coefficient-difference sum. `defect_cut_independent` proves exact equality when the cut moves within the frozen exterior. `ordinary_return_defect_exclusion` states the final result using the initial canonical ordinary digit length and that explicit weighted window.

For even initial classes, the proved relaxation is all99 residues and supplies no source-only exclusion. This does not remove the distinct four-step physical restrictions proved in [`PaperFourStepCentreSource`](four-step-centre-source-cancellation.md): the two-step relaxation deliberately forgets correlations between pairs.

## Verification and limits

All eight modules compile under Lean4.19.0. Independent `lean4checker` replay passed for all eight modules in8.5 seconds, with maximum resident memory604420KiB. All40 registered endpoint axiom prints use only `propext`, `Classical.choice`, and `Quot.sound`; the source scan found no prohibited proof escape. The independent semantic review checked the original report, sparse Python source, all actual digit/carry bridges, the exact relaxation, and the final ordinary weighted-defect wrapper. Publication additionally requires the repository's official isolated gate.

The proof covers every mathematical theorem in the source report. The separate random-window controls and numerical192/384/576-step demonstrations are not used to establish the unbounded statements. No periodic centre is constructed, no allowed residue is certified realizable, no unrestricted all-width centre nonexistence is claimed, and no decimal Lychrel instance or all-time ordinary orbit is proved.

Files: `lean/P196/DigitCarry/Centres/PairSourceClosure/`; registry fragment: `lean/registry.d/digit-carry/centres/pair-source-closure/PairSourceClosure.json`; compact result: [PaperPairSourceClosure](../../../results/digit-carry/conservation/physical-paired-source-closure.md).
