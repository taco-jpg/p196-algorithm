# Alternating high strips and stock-splice reductions

Lean 4.19.0, original decimal reverse-and-add semantics. This compact checkpoint
contains 52 source modules in dependency order (manifest.json inside the archive)
and a replay receipt. No complete Lychrel proof or original no-finite-DFA theorem
is claimed.

## Verified results

- `AlternatingChargeCertificate.no_long_alternating`: any actual literal-196
  ordinary alternating sum-27 strip at age at least five has length at most 72.
  The exact 25 cases have certified rank bounds, not empirical orbit bounds.
- `AlternatingUniformGiantActual.uniform_giant18`: a cofinal low-free,
  full-port synchronized high-rich uniform-gap family forces cofinal raw-18
  stock, removing the alternating alternative in that setting.
- `MatchedExitExtreme.matched_exit_extreme`: abundant actual matched high-to-nine
  exits under a local successor rank bound force a long true extreme stock.
- `ActualMixedReleaseSpacing`: exact cut-charge loss spacing and restricted
  noneroding boundary calendars; accessible release phases remain to be proved.
- `Recovery962SyntheticEvenInsertion`, `Recovery962TerminalNineRelease`,
  `SingleMatchedNineLoop`: exact physical charge and insertion/terminal facts.
  These do not by themselves establish an acceptance-neutral DFA splice.

Rebuild in a fresh directory: extract the archive, use Lean 4.19.0 and the
official lean4checker v4.19.0, set LEAN_PATH to the extracted root, compile
manifest.json's compileOrder with `lean -j1 -DwarningAsError=true -DmaxRecDepth=100000 -o <module-path>.olean <module-path>.lean`, then replay the seven listed endpoints with lean4checker. Each replay passed with only propext, Classical.choice, Quot.sound where required. The archive SHA-256 is d908c2eb5e6d6388f460b207c659c20e126e8a9ff4db2148fe80ef4c7a0ae28d.
