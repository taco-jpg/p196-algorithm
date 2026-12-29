# Complete source-only reproduction

The manifest lists50 whole ordinary inputs, totaling4,647,236 bytes. The31 external texts are under inputs; the19 current parser and binding files are used in place. All referenced source/audit/review inputs remain complete.

`node author/reproduce.mjs` runs only check_source.cjs and binding/check_binding.cjs against the complete pinned inputs. It never evaluates native_transcript_parser.cjs or calls a transcript parser. The CLI is supplied, not executed by this author. The returned runner is evaluated directly in the pure V8 host after complete publication readback.

Current author source checks311/0 and actual binding44/0 are separate from historical mathematical and parser reviews. Source/identity readiness is not native acceptance. Future execution identity remains null; Root owns the original save and actual invocation.
