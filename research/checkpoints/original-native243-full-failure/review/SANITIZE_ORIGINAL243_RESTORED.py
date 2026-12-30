import hashlib,json,re,zipfile
from pathlib import Path,PurePosixPath
BASE=Path("/workspace/scratch/da84c8fe8002/recovery245/original243")
ZIP=BASE/"P196_243_Original_Failed_18198271745.zip"
OUT=BASE/"review390"
URL=re.compile(rb'https?:(?://|\\/\\/)[^\s\x22\x27<>]+')
def identity(raw):
 return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def dump(x):return (json.dumps(x,ensure_ascii=False,indent=2)+"\n").encode()
def write_exact(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists() and path.read_bytes()!=raw:raise ValueError("Differing owned output: "+path.name)
 path.write_bytes(raw)
raw=ZIP.read_bytes();zid=identity(raw)
assert zid=={"bytes":1605057,"sha256":"515130deee26d998ea84a869a5c4288e351a58a27d5136e3138c58f7ec976c66","git_blob":"977697740b00796fec08296595d96e2dbd94188c"}
with zipfile.ZipFile(ZIP) as z:
 infos=z.infolist();names=[x.filename for x in infos]
 assert len(infos)==len(set(names))==21 and sum(x.file_size for x in infos)<4000000
 assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and "\\" not in n and PurePosixPath(n).name!="private-download.json" for n in names)
 originals={x.filename:z.read(x) for x in infos}
entries=[]
def redact(member,original,relative,kind):
 pieces=[];spans=[];last=0;publicpos=0
 for m in URL.finditer(original):
  prefix=original[last:m.start()];pieces.append(prefix);publicpos+=len(prefix)
  token=("REDACTED_URL_SHA256_"+hashlib.sha256(m.group()).hexdigest()).encode("ascii")
  pieces.append(token)
  spans.append({"original_start_byte":m.start(),"original_end_byte":m.end(),"original_bytes":len(m.group()),"original_sha256":hashlib.sha256(m.group()).hexdigest(),"sanitized_start_byte":publicpos,"sanitized_end_byte":publicpos+len(token),"replacement_ascii":token.decode("ascii")})
  publicpos+=len(token);last=m.end()
 pieces.append(original[last:]);public=b"".join(pieces)
 assert not URL.search(public)
 if member.endswith(".json"):json.loads(public)
 public.decode("utf-8")
 write_exact(OUT/relative,public)
 entries.append({"member":member,"kind":kind,"original":identity(original),"sanitized":identity(public),"sanitized_relative_path":relative,"redaction_spans":spans,"other_bytes_literal":True})
for n,b in originals.items():redact(n,b,"sanitized/"+n,"ORIGINAL_ARTIFACT_MEMBER")
for name in ["ACQUISITION.json","REQUEST_CONTEXT.json"]:
 src=BASE/name
 if src.is_file():redact("root_data_acquisition/"+name,src.read_bytes(),"sanitized/root_data_acquisition/"+name,"ROOT_DATA_ONLY_CONTEXT")
manifest={"schema":"p196-390-original243-failed-data-deterministic-redaction-map-v1","original_zip":zid,"original_private_library_file":"libfile_0afecac1c30881918820dd20ae31cce4","archive_members":21,"supplementary_members":len(entries)-21,"private_original_preserved":True,"private_download_file_read":False,"policy":"Replace every complete HTTP(S) URL span, including official-release and transport URLs, with its deterministic SHA256 marker. No original URL value is published. Every other byte remains literal.","members":entries,"total_url_spans":sum(len(e["redaction_spans"]) for e in entries),"changed_member_count":sum(bool(e["redaction_spans"]) for e in entries),"operations":{"download":0,"native":0,"PREPARE":0,"provider_proof":0}}
write_exact(OUT/"REDACTION_MAP.json",dump(manifest))
assert identity(ZIP.read_bytes())==zid
print(json.dumps({"map":identity(dump(manifest)),"archive_members":21,"supplementary_members":len(entries)-21,"url_spans":manifest["total_url_spans"],"changed_members":manifest["changed_member_count"],"unchanged_original_zip":zid,"public_receipt":next(e["sanitized"] for e in entries if e["member"]=="LEAN_VERIFICATION.json"),"public_log":next(e["sanitized"] for e in entries if e["member"]=="logs/01_OneEightLow111FourLowerBaseFourReturn_compile.log")},indent=2))

