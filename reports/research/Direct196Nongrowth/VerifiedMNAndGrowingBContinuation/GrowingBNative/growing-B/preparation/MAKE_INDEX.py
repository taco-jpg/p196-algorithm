import pathlib,json,hashlib
BASE=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111")
ROOT=BASE/"growing-B"
def pin(p):
 b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
rows=[]
target="P196/Direct196Nongrowth/NOPQGrowingBCompatibility.lean"
for f in sorted(ROOT.rglob("*")):
 if not f.is_file():continue
 rel=str(f.relative_to(ROOT))
 if rel.startswith("publication-index/"):continue
 if rel.startswith("native-0001/objects/"):continue
 if rel.startswith("native-0001/sources/") and rel!="native-0001/sources/"+target:continue
 v=pin(f);v["relative"]="growing-B/"+rel;v["remote_status"]="AWAITING_CREATE_ACK"
 ack=BASE/"publication-index/acks"/(v["git_blob"]+".json")
 if ack.exists():v["remote_status"]="CREATE_ACK_EXISTS";v["ack_path"]=str(ack)
 rows.append(v)
unique={}
for x in rows:
 if x["git_blob"] not in unique:unique[x["git_blob"]]=dict(x,aliases=[])
 unique[x["git_blob"]]["aliases"].append(x["relative"])
report={"schema":"support388-growing-B-upload-index-v1","root":str(ROOT),"members":rows,"member_count":len(rows),"unique_blobs":list(unique.values()),"unique_count":len(unique),"native_objects_archived_only":True,"copy_only_dependency_count":25,"reused_archive_code":"5a6ae6ff835dde2cb7aff0860362f1f288636f46","original8_native_calls":0}
out=ROOT/"publication-index";out.mkdir(exist_ok=True)
p=out/"UPLOAD_INDEX.json"
with p.open("x") as f:json.dump(report,f,ensure_ascii=False,indent=2);f.write(chr(10))
print(json.dumps({"index":pin(p),"members":len(rows),"unique":len(unique),"awaiting":sum(x["remote_status"]=="AWAITING_CREATE_ACK" for x in unique.values())}))
