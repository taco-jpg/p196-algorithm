# Agent14ChargeSaturation

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperChargeSaturation](../../../lean/registry.d/digit-carry/charges/saturation/ChargeSaturation.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For the two reachable base-10 p8/m20 lattices rec0/rec1, all three necessary centre congruences mod 3, 9 and 11 for an even-to-odd complemented 18-step half-return and ordinary 80-step return are jointly satisfiable at every sufficiently long length and every centre half-width w>=3.
Three legal coefficients (u,v,2r) constructively attain all 297 residue triples. These charges alone cannot exclude such a centre at any width w>=3.
Scope: modular feasibility only, not actual reverse-and-add transitions, a finite centre, other invariants, a decimal Lychrel certificate or 196.
Proof: `reports/boundaries/complement-compatibility/complemented-centre-modular-feasibility.md`.
Code and independent exhaustive checker: `calculation/digit-carry/carry-perturbations/charge-and-parity/charge_saturation.py`, `agent14_charge_saturation_independent.cpp` (same directory).
Reproduce: `python3 calculation/digit-carry/carry-perturbations/charge-and-parity/charge_saturation.py`; `g++ -O2 -std=c++17 calculation/digit-carry/carry-perturbations/charge-and-parity/charge_saturation_independent.cpp -o /tmp/p196_agent14_charge && /tmp/p196_agent14_charge`.
Controls: 297/297 residue classes (uncapped), 1,280 direct rec0/rec1 pairword cases, independent enumeration of 3,610 triples.
