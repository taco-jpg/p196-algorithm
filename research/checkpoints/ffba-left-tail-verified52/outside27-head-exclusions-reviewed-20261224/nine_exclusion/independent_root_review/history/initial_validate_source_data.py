from pathlib import Path
import hashlib,json,re
root=Path(__file__).parent
src=root/"sources"
H=lambda b: hashlib.sha256(b).hexdigest()
m=json.loads((src/"manifest.json").read_text())
d=json.loads((src/"dependency_bindings.json").read_text())
s=json.loads((src/"endpoint_statements.json").read_text())
r=json.loads((src/"axiom_registry.json").read_text())["PhaseFifteenHeadNineExclusion"]
core_raw=(root/"accepted394_core.json").read_bytes()
assert H(core_raw)==d["accepted394_core_sha256"]
core={x["module"]:x for x in json.loads(core_raw)["pairs"]}
all_endpoints=[];pins=[]
for row in m["modules"]:
 raw=(src/row["source_path"]).read_bytes();text=raw.decode()
 assert H(raw)==row["source_sha256"] and len(raw)==row["source_utf8_bytes"]
 assert re.findall(r"^import (\\S+)",text,re.M)==row["imports"]
 assert not re.search(r"\\b(?:sorry|admit|native_decide|unsafe)\\b|^axiom\\s",text,re.M)
 public=re.findall(r"^theorem (\\w+)",text,re.M)
 assert public==[ep.rsplit(".",1)[-1] for ep in row["endpoints"]]
 assert re.findall(r"^#print axioms (\\w+)",text,re.M)==public
 for ep in row["endpoints"]:
  start=text.index("theorem "+ep.rsplit(".",1)[-1]);end=text.index(" := by",start)
  assert text[start:end]==s[ep]
  assert r["endpoint_modules"][ep]==row["module"]
 all_endpoints.extend(row["endpoints"])
 pins.append({"path":row["source_path"],"sha256":H(raw),"bytes":len(raw)})
assert all_endpoints==r["endpoints"] and len(s)==len(all_endpoints)==3
assert m["module_count"]==2 and m["endpoint_audit_count"]==3 and m["outside_completion27"]
fixture=Path("/tmp/p196_accepted394_metadata_fixture")
for row in d["accepted_direct_dependencies"]:
 assert core[row["module"]]==row
 candidates=list(fixture.glob("*/records/"+row["module"].replace(".","_")+"/source.lean"))
 matches=[p for p in candidates if H(p.read_bytes())==row["source_sha256"]]
 assert matches,row["module"]
 target=root/"accepted_api"/(row["module"].split(".")[-1]+".lean.txt")
 target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(matches[0].read_bytes())
pending=d["pending_direct_dependencies"][0]
p=Path(pending["complete_packet"])/(pending["module"].split(".")[-1]+".lean")
raw=p.read_bytes();assert H(raw)==pending["source_sha256"] and len(raw)==pending["source_utf8_bytes"]
(root/"pending_api").mkdir(exist_ok=True)
(root/"pending_api"/p.name).write_bytes(raw)
report={"schema":"p196-phase15-head-nine-later-root-source-data-check/v1","status":"PASS_EXACT_SOURCES_ENDPOINTS_AND_IMPORT_BINDINGS","sources":pins,"endpoint_headers":3,"accepted_direct_tuples":3,"pending_direct_tuples":1,"source_edits":0,"compiler_calls":0,"checker_calls":0,"numeric_queries":0,"accepted_object_reads":0,"proof_acceptance":False,"p196_decided":False}
(root/"validation.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
