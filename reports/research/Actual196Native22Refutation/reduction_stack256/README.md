# Bounded native22 stack repair diagnostic

The first isolation run51628329105 is preserved at4c4ebda2aa7cee0cdc5e5bfb2489c64daa595567. ImportOnly succeeded in0.669s. The256-clause decide reduction exhausted memory in37.542s. The full relabel rfl reduction and full LRAT reduction both exited134 with a stack-overflow diagnostic in2.970s and25.520s. No proof was accepted.

This packet changes only the execution stack for the two failed full reductions. Lean4.19 documents `-s` in KiB; both `-s262144` and the OS soft stack are set to256MiB. One compiler worker, the8GiB address-space cap, unchanged source bytes and1200-second per-file caps remain. ImportOnly and RelabelBlock are not repeated. Existing sources, objects, verifier, acceptance policy and trace inputs remain unchanged.

Compiler results and genuine outputs are retained immediately on the separate owned diagnostic branch. A successful compiler diagnostic is not canonical kernel acceptance. No solver, trajectory evaluation, new checker or main publication occurs.
