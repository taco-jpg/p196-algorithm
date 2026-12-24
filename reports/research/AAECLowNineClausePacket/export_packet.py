"""Bounded public export of actual receipts and independently audited data."""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, json, os, resource, sys
parser=argparse.ArgumentParser()
parser.add_argument("--manifest",type=Path,required=True)
parser.add_argument("--output",type=Path,required=True)
args=parser.parse_args()
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(60,60))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
config=json.loads(args.manifest.read_bytes())
root=args.output.resolve()
MAX_STDOUT=2*1024**2
CHUNK=3072
MARKER="AAEC_LOW9_PACKET_EXPORT "
def digest(data): return hashlib.sha256(data).hexdigest()
def path_for(text):
 p=PurePosixPath(text)
 assert text and not p.is_absolute() and ".." not in p.parts and str(p)==text
 result=(root/p).resolve()
 assert result.is_relative_to(root)
 return result
execution=path_for("EXECUTION.json")
report=None
if execution.is_file() and execution.stat().st_size<=128*1024:
 report=json.loads(execution.read_bytes())
passed=bool(report and report.get("status")=="passed" and
 [s.get("name") for s in report.get("stages",[])]==["proof_intake","emit","audit"] and
 all(s.get("native_returncode")==0 and s.get("wall_timeout") is False for s in report["stages"]))
if passed:
 try:
  assert report["manifest_sha256"]==digest(args.manifest.read_bytes())
  verified={}
  for stage,expected in zip(report["stages"],config["stages"]):
   assert stage["name"]==expected["name"]
   assert stage["receipt_path"]==expected["receipt_path"]
   receipt_path=path_for(stage["receipt_path"])
   assert receipt_path.is_file() and receipt_path.stat().st_size<=1024*1024
   raw=receipt_path.read_bytes()
   assert digest(raw)==stage["receipt_sha256"]
   receipt=json.loads(raw)
   for key,value in expected["required_receipt_fields"].items():
    assert receipt[key]==value
   verified[stage["name"]]=receipt
  assert verified["audit"]["status"]=="PASS"
  fragment=path_for("fragment/fragment.cnf.gz")
  expected=verified["audit"]["actual_clause_audit"]["files"]["fragment.cnf.gz"]
  assert fragment.is_file() and fragment.stat().st_size==expected["bytes"]<=32*1024**2
  assert digest(fragment.read_bytes())==expected["sha256"]
  packed=verified["proof_intake"]["selected_object_export"]
  if packed["enabled"]:
   obj=path_for("proof/"+packed["path"])
   assert obj.is_file() and obj.stat().st_size==packed["bytes"]<=512*1024
   assert digest(obj.read_bytes())==packed["sha256"]
 except (AssertionError,KeyError,ValueError,OSError,TypeError):
  passed=False
selected=[]
omitted=[]
for item in config["exports"]:
 rel=item["path"];p=path_for(rel)
 if not p.is_file():
  omitted.append({"path":rel,"reason":"not_created"});continue
 size=p.stat().st_size
 if item["binary"] and not passed:
  omitted.append({"path":rel,"reason":"complete_native_audit_not_passed","bytes":size});continue
 assert 0<item["maximum_bytes"]<=512*1024
 if size>item["maximum_bytes"]:
  omitted.append({"path":rel,"reason":"per_file_export_bound","bytes":size});continue
 data=p.read_bytes()
 assert len(data)==size
 selected.append({"path":rel,"bytes":size,"sha256":digest(data),
  "optional":item.get("optional",False),"data":data})
if report and not passed:
 for stage in report.get("stages",[]):
  if stage.get("native_returncode")==0 and stage.get("wall_timeout") is False:continue
  rel=stage["log"];p=path_for(rel)
  if p.is_file():
   with p.open("rb") as stream:data=stream.read(16384)
   selected.append({"path":rel,"bytes":len(data),"sha256":digest(data),
    "optional":False,"diagnostic_prefix_only":True,
    "complete_bytes":p.stat().st_size,"data":data})
def render(files,missing):
 records=[{"record":"begin","verified_complete_packet":passed,"files":len(files)}]
 for item in files:
  meta={k:v for k,v in item.items() if k not in ("data","optional")}
  data=item["data"];count=(len(data)+CHUNK-1)//CHUNK
  records.append({"record":"file_begin",**meta,"chunks":count})
  for index in range(count):
   chunk=data[index*CHUNK:(index+1)*CHUNK]
   records.append({"record":"file_chunk","path":item["path"],"index":index,
    "bytes":len(chunk),"base64":base64.b64encode(chunk).decode("ascii")})
  records.append({"record":"file_end","path":item["path"],"sha256":item["sha256"],"bytes":len(data)})
 records.append({"record":"complete","verified_complete_packet":passed,
  "files":len(files),"omitted":missing,"artifact_upload_verified_here":False})
 return "".join(MARKER+json.dumps(x,sort_keys=True,separators=(",",":"))+"\n" for x in records)
encoded=render(selected,omitted)
while len(encoded.encode("utf-8"))>MAX_STDOUT and any(x["optional"] for x in selected):
 victim=max((x for x in selected if x["optional"]),key=lambda x:x["bytes"])
 selected.remove(victim)
 omitted.append({"path":victim["path"],"reason":"aggregate_export_bound","bytes":victim["bytes"],"sha256":victim["sha256"]})
 encoded=render(selected,omitted)
if len(encoded.encode("utf-8"))>MAX_STDOUT:
 omitted.extend({"path":x["path"],"reason":"aggregate_bound_metadata_only","bytes":x["bytes"],"sha256":x["sha256"]} for x in selected)
 encoded=render([],omitted)
assert len(encoded.encode("utf-8"))<=MAX_STDOUT
sys.stdout.write(encoded)
sys.stdout.flush()
