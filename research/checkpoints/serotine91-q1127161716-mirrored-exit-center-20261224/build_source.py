import json
from pathlib import Path
p = Path(__file__).resolve().parent
c = json.loads((p / "CONSTRUCTION.json").read_text())
(p / c["source_filename"]).write_text("".join(c["sections"]))
m = c["metadata"]
a = m["audit_header"] + "\n".join(m["type_examples"]) + "\n" + "".join("#print axioms " + e + "\n" for e in m["endpoints"])
(p / "ImportedAudit.lean.txt").write_text(a)
