# Independent review of the unbounded local collar certificate

Selected source: a24fdd582bcc7cd4d370580651946f117c88b27a.
Result: PASS; source-only, native pending.

The full closed endpoint retains all three claims: LocalCollarWitness19,
LocalCollarWitness(17+2*n) for every Nat n, and arbitrarily large local markers.
There is no additional caller premise. The imported example preserves both
universal quantifiers and the complete three-conjunct result.

## Model and exact finite certificate

The source tracks eight row labels u,t,s,r,q,a,b,p and seven columnwise joins.
Each state contains two delayed coefficients plus sixteen carry bits.
The local row equations preserve the distinction between the growing u/q
emission using the current reflected carry and the nongrowing emission
using the next reflected carry.

Independent BigInt arithmetic checks only the26 listed cells:
four fixed inlet cells, two cycle cells and twenty suffix cells.
All832 coefficient-bound/carry/emission predicates pass.
The source literals equal the saved certificate and the original saved
prefix/nine/tail path records. The prefix is re-extracted from saved
row/carry arrays, without reconstructing numerical histories.

The cycle11818648 ->611992 ->11818648 emits9 twice and restores every
state component. Thus it can be inserted before the unchanged saved suffix.
No complete adjacency table or new state search is needed for this argument.

## Proper centre

At final column i=j+6, u has width2*i. Its source cuts meet, its current
coefficient equals the preceding coefficient, and its outgoing reflected
cut equals the preceding low cut. The last equality is explicitly present;
the original engine's weaker centre filter alone is not used as the proof.

Rows t,s,r,q have width2*i+1, with even centre coefficients and crossing
carries. Rows a,b,p have width2*i+2, with equal outgoing centre cuts.
The two terminal cells remain literally unchanged for every repetition.

## Generic source proof

The four structural inductions prove validity, output sequence, length and
unchanged last-two-cell suffix. The fixed suffix has13 nines and7 tail cells.
After n repetitions it has13+2*n nines and20+2*n cells, so its marker is
17+2*n and final column j+6. The Nat subtraction is discharged with the
explicit identity17+2*n-4=13+2*n.

The source uses ordinary Std proof syntax and closed fixed decisions.
No concrete elaboration defect was found. This review is not a Lean run,
kernel replay, resource-fit measurement or native acceptance.

## Scope

LocalCollarWitness is a local scalar/path predicate, not Canonical,
Admissible or an actual196 orbit assertion. In particular this packet
does not reconstruct numeral histories at pumped widths, establish residue
preservation, or supply every downstream F8 step. The unbounded local
statement therefore refutes a finite marker bound based solely on this
declared local model; stronger actual-history constraints remain separate.

## Reproducibility

The independent verifier records60 checks,832 row-law predicates and all
four complete source/type/API/audit creation inverses. It consumes only the
saved exact inputs. It does not execute the retained graph engine, enumerate
the84942-state set, search transitions, recompute a numerical trajectory,
acquire provider artifacts, alter a controller or perform native/ref work.
