# Agent14ParityFlip

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [K1Finite](../../../lean/registry.d/periodic/bulk/finite-controls/K1Finite.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** Complete parity-changing physically aligned coefficient-complement classification of the four stored reachable decimal non-self-mirror absorbing lattices. For period-8 m20 rec0/rec1, only even-start d=18 mod80 and odd-start d=62 mod80 work for all overflow phases; rec2/m48 and p12/m9 have none.
The steady carries complement at the same glides. The two-stage complementary return takes at least 18+62=80 steps; a shortened 18-step centre certificate does not follow.
Scope: exact necessary exterior condition for arbitrary finite centre width, not a finite-centre existence/no-go, a decimal Lychrel certificate or a conclusion about 196. Complete finite proof, no state caps.
Proof: `reports/boundaries/complement-compatibility/parity-changing-centre-complement-classification.md`.
Full reproducible source: `calculation/digit-carry/carry-perturbations/charge-and-parity/parity_flip.py` plus independent checker `agent14_parity_flip_independent.cpp` in that directory.
Commands: `python3 calculation/digit-carry/carry-perturbations/charge-and-parity/parity_flip.py`; `g++ -O2 -std=c++17 calculation/digit-carry/carry-perturbations/charge-and-parity/parity_flip_independent.cpp -o /tmp/p196_agent14_independent && /tmp/p196_agent14_independent`.
