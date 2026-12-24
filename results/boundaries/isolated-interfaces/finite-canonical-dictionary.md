# Canonical finite interface dictionary and exact ordinary shifts
**Label: LEAN-VERIFIED**
Source: `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, Theorem D6, complementary phase cycles, and odd-phase return exclusion.
First/last departure cuts strip both constant tails, including empty sharp cores, and reconstruct the entire profile uniquely up to its recorded shift.
The explicit duplicate-free bounded-word cover has `sum_{k=0}^H 19^k` entries; two orientations give the stated upper bound `N_H`.
Adding `p` explicit distinct non9 tail phases and one escape state gives a finite record list of size `p*N_H+1`.
The concrete transition decodes a finite record, performs the actual unique-carry update, and normalizes its successor.
Accepted transitions reconstruct the actual row with a unique integer shift; width exceeding `H` is exactly the escape condition.
Phase, orientation, and normalized core determine the transition without extra carry-state factors.
Actual ordinary isolated transitions agree with this machine, and the recorded shift equals target cut minus source cut.
Every legal complementary nonextreme phase enters the displayed six- or two-cycle; odd tails cannot occur in a positive-length return.
Scope retains `H`, cyclic distinct-tail phases, and actual isolation hypotheses; no universal width bound or decimal Lychrel witness is supplied.
Lean: `lean/P196/Bands/Interfaces/InterfaceDictionary/` (9 modules, 51 endpoints); registry: `lean/registry.d/bands/interfaces/interface-dictionary/InterfaceDictionary.json`.
Details: `reports/boundaries/isolated-interfaces/finite-canonical-dictionary.md`.
