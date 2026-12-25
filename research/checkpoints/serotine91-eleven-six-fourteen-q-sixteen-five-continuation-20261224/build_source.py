from pathlib import Path
import json
p = Path(__file__).resolve().parent
c = json.loads((p / "CONSTRUCTION.json").read_text())
source = c["header"] + c["helpers"] + "\n"
source += c["newDecl"] + ":= by\n" + c["body"]
source += "\n#print axioms " + c["name"] + "\nend " + c["module"] + "\n"
examples, endpoints = [c["example"]], [c["endpoint"]]
audit = c["auditHeader"] + "\n\n".join(x.rstrip() for x in examples) + "\n\n"
audit += "\n".join("#print axioms " + e for e in endpoints) + "\n"
metadata = {"module": c["module"], "endpoints": endpoints, "type_examples": examples,
            "audit_header": c["auditHeader"], "audit_layout": "batched"}
(p / "ElevenSixFourteenQSixteenFiveContinuation.lean.txt").write_text(source)
(p / "ImportedAudit.lean.txt").write_text(audit)
(p / "ENDPOINTS.json").write_text(json.dumps(metadata, indent=2, ensure_ascii=False)+"\n")
