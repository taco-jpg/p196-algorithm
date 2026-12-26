# Original223 Clock proof-local repair

Selected source:5207a3b59edc247497c92b80195729de356335ed.
Baseline source:f4de3950ad419966cf4a3fd31883364412727d14.
Status:SOURCE_ONLY_NATIVE_PENDING. The selected repair has not been compiled.

## Exact observed trigger

Original run51917189506/job160515730305 at source9925838a716b3d5154344f5681b5e842a964b348 failed its build phase. Root's saved whole log is7a7e01b05c2d57aaada56234184dcca21b766775; the saved diagnostic record read for this repair is a3f1b15edb2a01d437a0641b6ecbdb510eec4719. No original provider log or artifact was acquired by this lane.

The actual Clock diagnostics identify:
- line95:6, no goals to be solved;
- line111:50, Omega could not establish the carry bound's1<=L premise;
- lines131:4,162:4,174:4,195:4,211:6,218:6, no goals to be solved.

All positions refer to the exact baseline source. These are measured diagnostics, not inferred locations.

## Eight exact source edits

Seven standalone trailing decide lines are deleted. Each follows the existing rw that already closes its concrete carry equality, as established by the actual no-goals error.

At line111 only the proof argument to carry_bounded is changed:
    (by omega)
becomes:
    (Nat.succ_le_of_lt hq.1)

The existing Admissible hypothesis supplies0<L through hq.1. The replacement directly supplies1<=L. It adds no mathematical premise or stronger width requirement.

No other source bytes change. The complete profile definition, all declaration headers, both full6/11 public statements, the entire two_incoming_two_eleven_clock body, all imports, source prints and resource options remain exact. Four existing declaration bodies are affected by the eight local edits; the other six declarations are byte-identical.

## API and audit preservation

Selected API:0e9ca3f21a27604ba296183545c43a0fd2395dea. Its only changes are three literal source-pin replacements. Every mathematical API field is unchanged.

Full types remain97b6801f8b2af142162bb0acf931cfd1f6ee5b2b.
The complete imported audit remainsb7b7f77ed07dd32bf82a457e7a04bbf610d06658.
Both complete examples still pass every unspecialized explicit argument to their qualified endpoints. The original audit uses qualified full examples and axiom prints; it is not replaced by a different audit shape.

The complete inverse fcbf216610db9e55cfae1fd57b73ffa8a4b36df7 contains eight source stages and three API-pin stages, with every before/after body and positional inverse.

## Validation and limits

The reproducible source verifier passes35 checks, including all eight actual diagnostic locations, all exact edits, complete forward/inverse identities, the full6/11 types, unchanged support definition, exact audit bodies and unchanged resources.

This is a source repair only. No successful compilation, official replay, full native audit or acceptance is claimed. Other original223 module failures remain outside this patch. No compiler, controller, workflow, reference or provider action was performed.
