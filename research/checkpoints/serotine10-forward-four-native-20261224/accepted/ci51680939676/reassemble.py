from pathlib import Path
import json,hashlib,zipfile
p=Path(__file__).resolve().parent
m=json.loads((p/"original-parts.json").read_text())
chunks=[]
for x in m["parts"]:
 b=(p/x["path"]).read_bytes()
 assert len(b)==x["bytes"] and hashlib.sha256(b).hexdigest()==x["sha256"]
 chunks.append(b)
b=b"".join(chunks)
assert len(b)==m["original_bytes"] and hashlib.sha256(b).hexdigest()==m["original_sha256"]
(p/"original.zip").write_bytes(b)
with zipfile.ZipFile(p/"original.zip") as z:
 assert z.testzip() is None and len(z.namelist())==m["original_members"]
print("Original artifact reconstructed and checked.")
