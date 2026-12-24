import io,json,hashlib,urllib.request,zipfile,tarfile,sys
from pathlib import PurePosixPath
H=lambda b:hashlib.sha256(b).hexdigest()
raw=urllib.request.urlopen(sys.argv[1],timeout=60).read()
assert len(raw)==2228734 and H(raw)=="8951e8f2fd0d23e69e0cea4d104773d0e128916cd02004e2781636f08ae98eb2"
z=zipfile.ZipFile(io.BytesIO(raw)); names=z.namelist()
assert len(names)==len(set(names))==len({n.casefold() for n in names})
mraw=z.read("manifest.json")
assert H(mraw)=="34b822a1f35005ad8d1ffc175caab89de32791fe6c475befd804b2a2a13cfcd8"
m=json.loads(mraw); cfg=json.loads(z.read("configuration.json"))
assert H(z.read("configuration.json"))==m["inputs_sha256"]=="6f3aa15a9f1176ba2ade1c5c0f73ce70aae4941c37cd414b12d0ef4d23f82565"
expected={"manifest.json","configuration.json",m["archive"]["name"]}|set(cfg["support_files"])|set(m["evidence"])|{"sources/"+p for p in m["sources"]}
assert set(names)==expected
for p,item in m["sources"].items():
 b=z.read("sources/"+p); assert H(b)==item["sha256"] and len(b)==item["bytes"]
for p,item in m["evidence"].items():
 b=z.read(p); assert H(b)==item["sha256"] and len(b)==item["bytes"]
for p,item in cfg["support_files"].items():
 b=z.read(p); assert H(b)==item["sha256"] and len(b)==item["bytes"]
archive=z.read(m["archive"]["name"])
assert H(archive)==m["archive"]["sha256"]=="80d87bc84bd0a837a4eaa56f5250af2f0cefbde543a23e58d0259057ae5f6048"
assert len(archive)==m["archive"]["bytes"]
t=tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz")
ms=t.getmembers(); assert len(ms)==len({e.name for e in ms})==len(m["archive"]["members"])
assert {e.name for e in ms}==set(m["archive"]["members"])
data={}
for e in ms:
 p=PurePosixPath(e.name); assert e.isfile() and not p.is_absolute() and ".." not in p.parts and p.parts[0]==".lake"
 b=t.extractfile(e).read(); item=m["archive"]["members"][e.name]
 assert H(b)==item["sha256"] and len(b)==item["bytes"]; data[e.name]=b
a=json.loads(z.read("acceptance.json")); v=json.loads(z.read("verification.json")); r=json.loads(z.read("resource.json"))
ledger_raw=data[".lake/kernel-replay-ok.json"]; ledger=json.loads(ledger_raw)
assert a["status"]==v["status"]==r["status"]=="passed" and m["status"]=="accepted"
assert a["source_commit"]==v["source_commit"]==r["source_commit"]==m["source_commit"]=="74a5e2c465e38777949a3bc4257c4ef346445874"
assert v["errors"]==r["violations"]==[] and r["canonical_returncode"]==0
assert H(z.read("verification.json"))==a["canonical_receipt_sha256"]=="3a27fcd66dbc8f2c106a57037f5a7588d2abcbc80fc84f989f4f55aa1622bf62"
assert H(z.read("resource.json"))==a["resource_receipt_sha256"]=="deba5862e6daf6998aaf72c4d4d28b1ffb108b774d2ee558dabaf4495aaabc9c"
assert m["missing_evidence"]==[]
records={}
for mod,item in dict(a["dependencies"],**{a["module"]:dict(a["object"],actual_saved_ledger_key=a["actual_saved_ledger_key"])}).items():
 stem=".lake/build/lib/lean/"+mod.replace(".","/")
 for suffix in [".olean",".ilean",".trace"]:
  b=data[stem+suffix]; assert H(b)==item[suffix]["sha256"] and len(b)==item[suffix]["bytes"]
 h=hashlib.sha256(v["toolchain"].strip().encode()); h.update(data[stem+".olean"]);h.update(data[stem+".trace"])
 key=h.hexdigest();assert key==item["computed_key"]==item["actual_saved_ledger_key"]==ledger[mod]
 records[mod]={"actual_saved_ledger_key":key,"object":{s:item[s] for s in [".olean",".ilean",".trace"]}}
assert v["phases"]["kernel_replay"]["accepted_module_keys"]=={a["module"]:ledger[a["module"]]}
assert v["phases"]["kernel_replay"]["accepted_unchanged_count"]==0
assert v["phases"]["axioms"]["endpoint_entries_checked"]==2
assert all(set(x)<=set(["propext","Quot.sound"]) for x in a["endpoints"]["observed_axioms"].values())
print(json.dumps({"status":"PASS_EXACT_ARTIFACT_READBACK_NO_LEAN_EXECUTION","artifact_id":17775524596,"zip_sha256":H(raw),"archive_sha256":H(archive),"manifest_sha256":H(mraw),"source_commit":a["source_commit"],"receipt_commit":"5eeb4b67140f80438cee2ac2d0ea659f74864573","zip_members":len(names),"tar_members":len(ms),"actual_ledger_sha256":H(ledger_raw),"actual_ledger_bytes":len(ledger_raw),"verified_actual_modules":records,"module_compile_replay_seconds":r["module_totals_seconds"][a["module"]]},sort_keys=True))
