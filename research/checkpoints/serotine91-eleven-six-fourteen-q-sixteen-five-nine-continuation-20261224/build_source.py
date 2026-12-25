from pathlib import Path
import json
p=Path(__file__).resolve().parent
c=json.loads((p/"CONSTRUCTION.json").read_text())
source=c["header"]+c["helpers"]+c["decl"]+":= by\n"+c["body"]
source+="\n#print axioms "+c["name"]+"\nend "+c["module"]+"\n"
metadata={"module":c["module"],"endpoints":[c["module"]+"."+c["name"]],
          "type_examples":[c["example"]],"audit_header":c["auditHeader"],"audit_layout":"batched"}
audit=c["auditHeader"]+c["example"]+"\n#print axioms "+metadata["endpoints"][0]+"\n"
(p/"ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt").write_text(source)
(p/"ImportedAudit.lean.txt").write_text(audit)
(p/"ENDPOINTS.json").write_text(json.dumps(metadata,indent=2,ensure_ascii=False)+"\n")
