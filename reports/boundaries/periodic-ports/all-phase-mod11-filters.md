# All-phase filters for the fixed R6 and V3 lattice targets

**LEAN-VERIFIED.** The exact accepted-edge conditions below imply 48 necessary R6 head residues and 144 necessary V3 head residues. The application supplies explicit constraints for the existing rooted synthesis targets. It supplies no edge or cycle witness.

## Exact statements

Let `B : Nat → List Nat` give the exterior coefficient head at each phase. All relevant heads have length64. `r6Target` and `v3Target` are the literal band and reflection-residue tables in `Filters.lean`. The edge at phase `i` has source `(B i, W_i, rho_i)` and target `(B ((i+1)%N), W_((i+1)%N))`. Assume `LatticeBand.ledgeOK 10` accepts every such edge for `i<N`. These are hypotheses about the existing exact checker, including its canonical-number transition and nonpalindrome guard.

| Target | Initial band | Initial reflection residue | Period | Constrained phases | Lean endpoint |
| --- | --- | --- | --- | --- | --- |
| R6 | `[18,12,6,6,12,18]` | 0 | 96 | Exactly `t%4=1` or `t%4=2`, 48 phases | `r6_all_phase_filters` |
| V3 | `[10,10,4]` | 2 | 144 | Every `0≤t<144` | `v3_all_phase_filters` |

For each case `c` in the corresponding checked list, the conclusion is `alternatingSum (B c.target) % 11 = c.residue`. Separate coverage theorems identify the lists of target indices exactly. The machine-readable copy is [phase_residues.json](../../../calculation/digit-carry/modular-charges/all-phase-rooted-width64/phase_residues.json); the authoritative tables are the Lean definitions `r6Cases` and `v3Cases`. In particular, phase1 gives R6 residue2 and V3 residue7, agreeing with the preceding phase-one application. The new coverage extends those specific filters to the remaining listed phases.

## Why each filter follows from two checked edges

Each table entry records a start phase `a`, target phase `t`, an admissible source center length `l`, and the output residue. Put `j=(a+1)%N` and `k=(j+1)%N`. `CaseValid` checks `k=t`, all index bounds, the two template-width lower bounds, the source and intermediate reflection residues, and the following arithmetic facts.

The source center has even length and its literal band has alternating sum zero. Since the exterior occurs with its reversal and has length64, the whole source coefficient word has alternating sum zero. This fact is checked for the listed band and width; even word length alone is not used to infer symmetry or zero charge.

The exact source edge and exact edge at `j` are the only transition checks used in this case's derivation. The global endpoint quantifies all accepted edges so that the argument applies uniformly to every listed case. For each of the two edges, the existing checker supplies `gamma≤1` and the exact generated target band. The finite table proves that choosing the other carry would give a different target band. Thus the actual carry is the listed clock10 carry, rather than an assumed independent model variable.

The source template therefore has value zero modulo11. Ordinary decimal reverse-and-add preserves zero residue modulo11: evaluating a coefficient word at10 has the same residue as its alternating sum, and reversal changes that alternating sum only by a sign. `LatticeBand.ledge_step` transfers this fact to the two exact target template values. The table checks that the final center length is odd. For a length64 head, the target alternating sum is twice the head alternating sum plus the alternating sum of the central band. The checked residue equation then determines the head residue modulo11.

For period3 bands, either parity of central width can be selected while keeping its residue modulo3; the V3 table makes a suitable even-width source choice for every target phase. For the period6 R6 target, the table selects exactly the48 phases in the stated coverage theorem. This proof uses no assumed decimal cycle: it derives necessary conditions conditional on the accepted-edge hypotheses.

## Attribution and scope

The modulo11 arithmetic is established background. `P196.Drafts.ComplementaryBulk.AlternatingCharge.AlternatingCharge` already contains alternating-sum identities, normalization congruence, overflow reset and scalar exterior charge results. `PaperMod11` formalizes the parity-correct gates for folded words and counter progressions. The small value/step congruence lemmas in `Core.lean` support this application and are not presented as new modular laws.

The exact ordinary transition is supplied by the existing `P196.LatticeBand.Cert` and `P196.LatticeBand.Step` modules, ultimately using `Agent120.Neutral` canonical digits and ordinary reverse-and-add. No new checker or reversal implementation is introduced. The literal bulk rows are the rows used by the existing rooted `compute_bg` targets; the finite Lean checks establish every fact needed from them.

These residue gates are consequences of the exact accepted edges. They add no mathematically independent restriction to a complete exact encoding. Explicit gates may help a solver propagate those consequences, but no speedup is claimed. The theorem does not prove that a separate binary SAT predicate is equivalent to `ledgeOK`; a filtered UNSAT answer requires its own soundness argument before it can exclude a broader search predicate.

No edge existence, period96/144 return, closed all-width certificate, infinite nonpalindromic orbit, or decimal Lychrel number is proved here.

## Verification

The two modules compile under the repository's Lean4.19.0 toolchain. Their declarations are replayed by `lean4checker`. The filter endpoints use only `propext`, `Classical.choice` and `Quot.sound`; the two finite coverage theorems use no axioms. The table checks use ordinary kernel-checked decision proofs. The repository gate is `python3 tools/verify.py --changed`.
