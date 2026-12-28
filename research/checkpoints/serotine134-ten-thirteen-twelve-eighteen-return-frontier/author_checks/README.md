# Full-history source author reproduction

Run `node reproduce.mjs` in this directory. It reads only the published ordinary INPUTS.json and bound checker/hash/report/check files. There is no network, Lean, shell, parser, diagnostic or proof-suite call. The returned MJS is also executed through the exported read-only run_returned_runner.cjs adapter.

The 180 checks cover complete inputs, public full types and callers, literal donor custody, all result fields, specific same-history proof connections, actual Git origins and the exact identity-only binding. They do not establish Lean elaboration, kernel correctness, independent mathematical approval or native acceptance.
