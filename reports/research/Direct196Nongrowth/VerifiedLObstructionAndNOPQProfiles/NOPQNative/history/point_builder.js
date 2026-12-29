import json,pathlib,hashlib,sys
d=json.loads(pathlib.Path(sys.argv[1]).read_text());root=pathlib.Path(d["root"]);root.mkdir(parents=True,exist_ok=False)
for k,rel in [("source","sources/P196/Direct196Nongrowth/NOPQMixedSixthProfiles.lean"),("audit","audit/ImportedAudit.lean")]:
 p=root/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(d[k],encoding="utf-8")
 b=p.read_bytes()
 if hashlib.sha256(b).hexdigest()!=d[k+"Pin"]["sha256"]:raise RuntimeError("write mismatch")
print(json.dumps({"status":"SOURCE_CONSTRUCTED_UNCOMPILED","root":str(root),"source":d["sourcePin"],"audit":d["auditPin"]},indent=2))
