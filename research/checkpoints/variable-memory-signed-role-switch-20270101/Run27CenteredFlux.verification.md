# Independent Lean replay

January 2, 2027. Exact checked source `a21de0c33e32afc5574ae9eb7267d5d17f8de341`. Replaces draft `696bdae96022a6e7c88632f817708fa1c3106025`. Splits three long conjunctions into individual `decide` goals; statements unchanged. Strict warning-as-error compilation under Lean 4.19.0 (commit 6caaee842e94) and official Lean4Checker e11f65c651edd58d68ba260015d2bfde5102cd7f both exit 0. 14 printed theorem axiom reports use only propext, Classical.choice, Quot.sound, or none. No sorryAx.

This certifies the exact scoped arithmetic statements, not the full physical adapter in the paper or any separate external theorem. No all-time Lychrel proof or repository-wide CI claim.
