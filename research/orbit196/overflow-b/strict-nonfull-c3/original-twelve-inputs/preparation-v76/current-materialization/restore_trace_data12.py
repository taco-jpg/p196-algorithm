#!/usr/bin/env python3
import hashlib,io,json,os,pathlib,time,zipfile
R=pathlib.Path("/workspace/scratch/efe76f9f3d86/original12_preparation")
P=R/"executor_source_v1/source_inputs/SELECTED120_INTERFACE.json"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
raw=P.read_bytes();assert pin(raw)=={"bytes":656787,"sha256":"c7b5abc81a31b5a796d125c0a1b22062bab84284cf65f9393563eb3dda7f14e8","git_blob":"b3ae449aafdd9a14f6e5c21871fb1190e7a1dafc"}
expected=[]
for i,r in enumerate(json.loads(raw)["pairs"]):
 t=r.get("historical_trace_evidence")
 ds=[t.get("historical_trace_descriptor")] if isinstance(t,dict) else [x["value"] for x in (t or []) if isinstance(x.get("value"),dict)]
 for d in ds:
  if d and isinstance(d.get("bytes"),int) and d.get("sha256"):expected.append((i,r["module"],d))
assert len(expected)==12
O=R/"trace_data";O.mkdir(exist_ok=False);started=time.monotonic()
A=R/"repository/research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/exact000-83-1-2/attempt2/original519545/collected/ARCHIVE/original.zip"
zbytes=b"".join(p.read_bytes() for p in sorted(A.glob("part-*")))
assert len(zbytes)==42016998 and hashlib.sha256(zbytes).hexdigest()=="586d33bac302df4877ec6446d78c640610f3e2da9ae749ee31cefdeb77cb2b36"
rows=[]
with zipfile.ZipFile(io.BytesIO(zbytes)) as z:
 for i,m,d in expected:
  rel=m.replace(".","/")+".trace"
  if i<83:
   member="host-admission/delta6_originals/lean/"+rel
   info=z.getinfo(member);b=z.read(info)
   origin={"kind":"ORIGINAL519545_RETAINED_ARCHIVE_MEMBER","member":member,"crc32":format(info.CRC,"08x"),"archive_sha256":"586d33bac302df4877ec6446d78c640610f3e2da9ae749ee31cefdeb77cb2b36"}
  else:
   p=R/"retained_input_carriers/selected36_current/traces"/rel
   assert p.is_file() and not p.is_symlink();b=p.read_bytes();origin={"kind":"EXACT_ALREADY_RECOVERED_HISTORICAL_TRACE","path":str(p)}
  q=pin(b);assert q["bytes"]==d["bytes"] and q["sha256"]==d["sha256"]
  p=O/"lean"/rel;p.parent.mkdir(parents=True,exist_ok=True)
  with p.open("xb") as f:f.write(b)
  os.chmod(p,0o644);assert p.read_bytes()==b
  rows.append({"module":m,"ledger_index":i,"expected":d,"origin":origin,"current_path":str(p),"identity":q})
receipt={"schema":"manager320-current-twelve-historical-traces-v1","status":"PASS_EXACT_TWELVE_DATA_TRACES","interface":pin(raw),"trace_data_root":str(O),"rows":rows,"original83_trace_count":6,"additional_historical_trace_count":6,"native_calls":0,"old_proof_replays":0,"original_provider_calls":0,"current_native_authority":None,"seconds":time.monotonic()-started}
(O/"CURRENT_TRACE_DATA_RESTORATION.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":receipt["status"],"trace_count":len(rows),"bytes":sum(x["identity"]["bytes"] for x in rows),"seconds":receipt["seconds"]}))
