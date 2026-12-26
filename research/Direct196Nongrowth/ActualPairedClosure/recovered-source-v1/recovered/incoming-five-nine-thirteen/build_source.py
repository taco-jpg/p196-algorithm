from pathlib import Path
import json
root=Path(__file__).resolve().parent
c=json.loads((root/"CONSTRUCTION.json").read_text())
endpoint=c["module"]+"."+c["name"]
source=c["header"]+c["helpers"]+c["declaration"]+":= by\n"+c["body"]+"\n#print axioms "+c["name"]+"\nend "+c["module"]+"\n"
audit=c["audit_header"]+c["example"]+"\n#print axioms "+endpoint+"\n"
meta={"module":c["module"],"endpoints":[endpoint],"type_examples":[c["example"]],"audit_header":c["audit_header"],"audit_layout":"batched"}
(root/"ElevenSixFourteenIncomingFiveNineThirteen.lean.txt").write_bytes(source.encode())
(root/"ImportedAudit.lean.txt").write_bytes(audit.encode())
(root/"ENDPOINTS.json").write_text(json.dumps(meta,indent=2,ensure_ascii=False)+"\n")
