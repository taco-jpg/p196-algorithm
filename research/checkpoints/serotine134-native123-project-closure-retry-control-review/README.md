# Reproduce the current independent control review

The current source is `100db472c581e41edc1a23532cfb64fbcde7970c`, bound at `9335aa0ef96ff3ca7827be4a3fb85365ebb03f6e`. The report is parented on actual author final `9e1069e4a8e29efc5d9d3975f4665a8e9b5e41e4`.

`reproduce.mjs` authenticates every complete declared ordinary UTF-8 input, reexecutes the complete independent JavaScript checker, and checks the exact current report contract. Run it from an authorized checkout with the required immutable Git objects present. `run_returned_runner.js` provides a read-only in-memory adapter for the complete returned program and rejects undeclared file reads and commands. It performs no Git fetch or original access.

Current result: 2,393 independent checks and 140 report-contract checks, zero failures. Author and historical counters are separate. The review retains the measured omission in the preceding status-focused control and verifies the complete current 123-row projection and 125-node dependency graph.
