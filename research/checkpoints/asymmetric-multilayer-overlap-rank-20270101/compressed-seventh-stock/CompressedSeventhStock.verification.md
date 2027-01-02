# Independent Lean replay

January 2, 2027. Exact checked Git blob: `a1785c3024ff2ba25e33aee3f19157572124475c`. Replaces uncompiled source `722a479666f5ed72149ad6e4140b29f64fa0bf8e` with proof-tactic/linter repairs only; the stated propositions are unchanged (named unused hypothesis changed to underscore-prefixed; equivalent associativity normalization). Strict Lean 4.19.0 (commit 6caaee842e94), `-j1 -DwarningAsError=true`, followed by the official Lean4Checker at e11f65c651edd58d68ba260015d2bfde5102cd7f, exited 0. 16 printed theorem axiom reports were limited to propext, Classical.choice, Quot.sound (or none). No sorryAx.

This receipt supersedes the source-only/pending verification status for the exact checked module. It certifies the Lean arithmetic statements, not the separate paper's whole-word adapter or an all-time decimal Lychrel orbit. Repository-wide CI is not certified by this stand-alone replay.
