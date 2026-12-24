# Global3/9 retry evidence verifier

This separate packet binds three proof-only local-let unfoldings in the original Global3/9 modules. It changes no theorem statement, definition, hypothesis, import, original imported audit, runtime, dependency acceptance requirement, or evidence-verification behavior. The previous failed run51683117237, verifier2f115 and contract06082 remain historical and unchanged.

The sole verifier-code change is its pinned contract digest. The contract changes only the three repaired source SHA256/Git-blob pairs and the controller SHA256. The controller itself changes only those three source-digest literals. The full original nine audit interfaces are retained in the contract and in source_contracts/audits.

Run only after an actual completed retry supplies the source commit, run/job/artifact metadata, original archive, and exact published packet inventory. Fill ACTUAL_RUN_BINDING.template.json from observed values; do not infer success. Invoke verify_actual_global.py using --actual, --packet, --run-binding, --active-workflow and a new --output directory. The default contract is the adjacent GLOBAL_EVIDENCE_CONTRACT.json.

Exit0 means the complete actual three-module/nine-endpoint evidence passed. Exit2 preserves a genuine failed execution and credits only a prefix whose strict compile, same-object official replay, original full-type/axiom audit, and guards all passed. Exit1 means unaccepted or contradictory evidence. No old proof is compiled or replayed by this verifier. P196 remains unresolved by these conditional frontier reductions.
