# Source-only parser reproduction

Run `node author_checks/reproduce.mjs` against the exported packet. It reconstructs all40 complete ordinary inputs and executes only the source/data checker. It never loads or calls a transcript parser, reads an original log, accesses the network, runs native/proof tools, or mutates refs/workflows.

The parser itself is `native_transcript_parser.cjs`; its Root-only application CLI is `run_parser.mjs`. Future actual activation/run/job/frozen-scope/original fields remain null in ACTUAL_INPUT_TEMPLATE.json. The separate author checker verifies exact source inverses and static bindings without feeding any transcript to the parser.
