import pathlib,json,hashlib
B=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/caller-canonical-r1")
v=json.loads((B/"INPUT.json").read_text())
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
old=v["old_source"];s=old;checks=[]
for a,b in v["edits"]:
 assert s.count(a)==1
 s=s.replace(a,b);checks.append({"replacement":a,"exactly_once":True})
assert pin(s.encode())==v["selected_source_pin"]
inverse=s
for a,b in reversed(v["edits"]):inverse=inverse.replace(b,a)
assert inverse==old;checks.append({"whole_inverse_exact":True})
for name in v["publics"]:
 def sig(z):
  a=z.index("theorem "+name);return z[a:z.index(" := by",a)]
 assert sig(s)==sig(old);checks.append({"public_type_literal":name})
for label,raw in [("SOURCE.lean",s),("AUDIT.lean",v["audit"])]:
 with (B/label).open("x") as f:f.write(raw)
assert pin(v["audit"].encode())==v["audit_pin"];checks.append({"audit_literal":True})
report={"status":"PASS_SOURCE_ONLY_API_REPAIR","checks":checks,"count":len(checks),"selected":v["selected_source_pin"],"audit":v["audit_pin"],"native":0,"old_author_omission_preserved":True}
with (B/"DELTA.json").open("x") as f:json.dump(report,f,ensure_ascii=False,indent=2);f.write(chr(10))
print(json.dumps(report,ensure_ascii=False))
