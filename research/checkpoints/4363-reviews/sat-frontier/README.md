# Independent completed-prefix software controls

PASS against exact cdcl_encoding.py SHA2567c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488. The oracle independently enumerates visited DFS leaves, then compares the encoded remaining leaves for88 three/four-variable stopping positions and1,380 assignments. Nontrivial variable/value orders, narrowed roots, old18 versus four-bit value2, repeated IDs, and true/false constants are included.

Only the two exact AST helper definitions completed_prefixes and blocker_clause are executed. No top-level adapter import, arithmetic circuit, P196 model, SAT solver, or owner mutation occurs in the controls. This is software evidence, not a Lean theorem or solver verdict. Reproduce: python3 check-completed-prefixes.py /path/to/cdcl_encoding.py controls.json .

A separate read-only comparison confirms actual cdcl-model.json SHA256f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58 uses the exact paired rootDomains and all34 completed prefixes already preserved in checkpointd7814f18. It keeps28,096 original IDs and17,040 original-plus-checked-pair constraints. Physical arithmetic review belongs to orbit_research. Every candidate still requires the original physical validator and concrete Lean acceptance; no JS/CNF formal equivalence is claimed.
