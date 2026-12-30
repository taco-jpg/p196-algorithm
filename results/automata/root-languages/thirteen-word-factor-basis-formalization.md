# Complete open-root factor basis
**Label: LEAN-VERIFIED**
Source: `results/automata/root-languages/complete-decimal-forbidden-factor-basis.md`, complete mathematical PAPERPROOF.
The actual decimal root transition retains every coefficient from 0 through 18.
The positive-state F1 edge bridge is proved; open paths remain distinct from F1's closed language.
The reachable full-word/suffix subset-pair graph has exactly 42 distinct states, 8 killing edges and 21 states that can reach a killing edge.
A strictly decreasing rank proves the surviving core acyclic and bounds every remaining killing path by 11 bits.
Complete finite path enumeration gives exactly the source's 13 substring-minimal dead words.
Every proper factor of each listed word is live; an arbitrary-length word is dead exactly when it contains one of them.
The greatest minimal dead-word length is exactly 12.
Every actual canonical root column avoids all 13 factors at every cyclic position, including wraparound.
The separate weighted Aho automaton and necklace census are outside this package.
Lean: `lean/P196/Automata/RootLanguages/RootFactorBasis/` (8 modules, 37 endpoints); registry: `lean/registry.d/automata/root-languages/root-factor-basis/RootFactorBasis.json`.
Details: `reports/automata/root-languages/thirteen-word-factor-basis-formalization.md`.
