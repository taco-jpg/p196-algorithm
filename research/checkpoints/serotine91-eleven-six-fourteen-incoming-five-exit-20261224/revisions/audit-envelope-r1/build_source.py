from pathlib import Path
import json

p = Path(__file__).resolve().parent
c = json.loads((p / "CONSTRUCTION.json").read_text())
source = c["header"] + c["helpers"] + c["privateSource"] + "\n"
source += c["pDecl"] + ":= by\n" + c["pBody"] + "\n"
source += c["aDecl"] + ":= by\n" + c["aBody"] + "\n"
source += "#print axioms " + c["pName"] + "\n#print axioms " + c["aName"]
source += "\nend " + c["module"] + "\n"
audit = c["auditHeader"] + "\n\n".join(x.rstrip() for x in c["examples"]) + "\n\n"
audit += "\n".join("#print axioms " + e for e in c["endpoints"]) + "\n"
(p / "ElevenSixFourteenIncomingFiveExit.lean.txt").write_text(source)
(p / "ImportedAudit.lean.txt").write_text(audit)
metadata = {"module": c["module"], "endpoints": c["endpoints"],
            "type_examples": c["examples"], "audit_header": c["auditHeader"],
            "audit_layout": "batched"}
(p / "ENDPOINTS.json").write_text(json.dumps(metadata, indent=2, ensure_ascii=False)+"\n")
