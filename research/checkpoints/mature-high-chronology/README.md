# Mature high chronology and H13 ancestry

This 185-module delta preserves exact original Lean 4.19.0 chronology proofs; 243 source modules in the full dependency closure. The independently replayed finite reader and cube gates certify the indicated all-width branches. They do NOT prove the full literal 196 conjecture.

- `ReaderCubeFinal`: actual high-only GFFF branch exclusion, including complete 434-cube reader cover.
- `TwelveClockCubeFinal`, `NineClockCubeFinal`, `UnifiedHighOnlyParam`: exact original high-only mature temporal branch reductions (all stated parameters, not finite width samples).
- `H13Last`, `H13Residue`: the remaining H13 non-high-only branch forces specific twelve-clock ancestry, odd oldest width and literal age modulo six.
- `H13OlderHeads`, `H13OlderGrowth`: exact preceding head options and exclusion of an older growth branch at every admissible width.
- `H13PhysicalProjection`: no inductive safety barrier using only elapsed age, exact width and first four raw coefficients. Different genuine completions of adjacent projected steps need not be the same actual orbit.
- `FlatImagePhysical`: exact four-port inverse flat-row language and a pair of full reduced-word aliases demonstrating why mod-nine labels alone cannot capture ancestry.

For replay, download the two unchanged baseline source-only archives listed in manifest and extract each in a separate folder. Extract this delta in a new root. For every `source` record marked growth or low, copy its path from that baseline's `source/` directory into the replay root, checking the listed SHA-256; leave delta files intact. Compile `compileOrder` with `LEAN_PATH` set to extracted root, `lean -j1 -DwarningAsError=true -DmaxRecDepth=100000 -o <module>.olean <module>.lean`, then use official lean4checker on the listed endpoints. Only standard allowed axioms. Full-body older-flat ancestry remains unresolved.

Delta SHA-256: fdeacf5a24244fc6f4c55c1b1f5fe056193e27d15cca210b2741196470b1f60e.
