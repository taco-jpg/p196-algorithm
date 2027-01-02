# Independent Lean replay

January 2, 2027. Exact checked Git blob: `81feff9e02fbf9c642051f48c9ab657e75b3c158`. Replaces uncompiled source `443e83065f37fd3294e3411b5c38395ba4631a1c` with proof-tactic/linter repairs only; the stated propositions are unchanged (explicit bounded carry cases). Strict Lean 4.19.0 (commit 6caaee842e94), `-j1 -DwarningAsError=true`, followed by the official Lean4Checker at e11f65c651edd58d68ba260015d2bfde5102cd7f, exited 0. 8 printed theorem axiom reports were limited to propext, Classical.choice, Quot.sound (or none). No sorryAx.

This receipt supersedes the source-only/pending verification status for the exact checked module. It certifies the Lean arithmetic statements, not the separate paper's whole-word adapter or an all-time decimal Lychrel orbit. Repository-wide CI is not certified by this stand-alone replay.
