#10690 proof-only scalar-cell repair

Status: UNCOMPILED. Original actual compilation run51674303242, source859bf2306a66ddf8e4c7e29c0c3df82412938c8f, failed after98.425185537 seconds with the sole diagnostic INTERNAL PANIC: out of memory. The8GiB memory limit and both1200-second time limits remain unchanged. No theorem or line was identified, no target object was produced, and neither replay nor audit ran. Permanent failure carrier:a4bff38de9fbf667408600596b34458eb8262ea3.

This repair isolates arithmetic in private numeric contexts. Twelve fixed nongrowth cell lemmas each use only one coefficient, its next low carry, and its next high carry. Growth has separate outer and interior cells; its final impossible cells use only the next-low quotient and the actual emission, with a one-bit high-carry bound where required. Private extraction lemmas instantiate these cells from the same actual q, carry, mirrored indices, and terminal branch.

The three public raw inverse bodies contain zero omega calls. Their physical coordinates are discharged through already elaborated private scalar lemmas. Width and index arithmetic are also isolated before any physical cell is constructed. The final Support5 15 contradiction is checked in its own private context. This is a plausible reduction of proof-elaboration load, not a diagnosis of an exact failed theorem.

All six public theorem headers are byte-identical to the original. The sole import, PrefixFour definition, all public conclusions, and the2805-byte full intended-type audit are unchanged. The canonical pullback and orbit-shift proofs are retained; only the exact four-step proof's final arithmetic call is delegated to the private Support contradiction.

Prefix10690Ancestry.r1.json contains the exact two unique before/after replacements reconstructing the entire repaired source, original/repaired source pins, all six unchanged public headers, unchanged audit pins, and exact actual-failure provenance. The original source and complete failed evidence remain in the immutable parent history. Actual compile receipt/log copies accompany this checkpoint.

Root's38 scalar controls were saved separately at58424ff9dce6875c3519b94e928c141e07f09d0e. They were not rerun here. This checkpoint introduces no resource increase, native run, branch activation, ref update, main-build edit, holes, native_decide, or new axioms. Runtime feasibility and formal acceptance remain pending.
