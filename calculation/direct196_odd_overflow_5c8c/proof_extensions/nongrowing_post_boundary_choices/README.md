# Nongrowing post-boundary choices

Status: SOURCE_ONLY_UNCOMPILED. Native compilation and independent source review are pending.

The source uses the original folded-transducer state, transition, emission, stepChoices and productStep definitions. Its sole direct import is the accepted BGrowingYEightObstruction provider.

Codes 64, 65, 66 and 67 denote states (overflow, low, high, delay, started) = (0, 0, 0, -1, true), (0, 0, 1, -1, true), (0, 1, 0, -1, true) and (0, 1, 1, -1, true). Among outputs 0 through 18, exactly code66/output0 and code65/output18 have no incoming choice. Every interior output 1 through 17 has a bounded original transition and singleton product membership.

The fixed 32-output cycle uses the four already-saved literal paths 64→64, 65→64, 66→67 and 67→67. A finite certificate checks only their 128 supplied steps. The accepted general prefix-membership theorem gives the four whole-word memberships without evaluating the full transfer relation.

The JavaScript check reproduces all 76 original single-column queries (2,888 candidate pairs), compares the exact saved row0 table, and validates the 128 supplied macro steps. All 357 author checks pass. This is computational evidence separate from the uncompiled Lean source. The previous 128-port graph is inherited as provenance and is not recertified here.

The full4 audit contains the complete four public propositions and their fully qualified axiom-print names. The package makes no actual196 or whole ordinary-word claim and introduces no canonical/centre assumption.
