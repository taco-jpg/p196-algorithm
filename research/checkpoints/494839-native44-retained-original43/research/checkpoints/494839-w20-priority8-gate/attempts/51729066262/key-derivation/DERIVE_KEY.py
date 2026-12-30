#!/usr/bin/env python3
"""Derive one actual object key from two retained original output members."""
import hashlib,json,pathlib,resource,shutil,subprocess,tarfile,urllib.request,zipfile
ROOT=pathlib.Path(__file__).resolve().parent
resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
raw=(ROOT/"INPUTS.json").read_bytes(); cfg=json.loads(raw)
def sha(data): return hashlib.sha256(data).hexdigest()
def need(v,m):
    if not v: raise AssertionError(m)
archive=ROOT/"original-partial.zip"
retained=ROOT/"retention-copy.zip"
need(not archive.exists() and not retained.exists(),"Refuse duplicate retained transfer")
url=json.loads((ROOT/"RUNTIME_DOWNLOAD.json").read_text())["download_url"]
h=hashlib.sha256(); n=0
try:
    with urllib.request.urlopen(url,timeout=60) as response, retained.open("xb") as out:
        while True:
            block=response.read(1<<20)
            if not block: break
            n+=len(block);need(n<=cfg["retention_copy"]["bytes"],"Retained copy too large")
            h.update(block);out.write(block)
finally:
    (ROOT/"RUNTIME_DOWNLOAD.json").unlink(missing_ok=True)
need(n==cfg["retention_copy"]["bytes"] and h.hexdigest()==cfg["retention_copy"]["sha256"],"Retained copy ZIP differs")
with zipfile.ZipFile(retained) as outer:
    selected=[x for x in outer.infolist() if x.filename=="partial.zip"]
    need(len(selected)==1 and selected[0].file_size==cfg["original_archive_bytes"],"Retained original partial member differs")
    with outer.open(selected[0]) as src, archive.open("xb") as out:
        h=hashlib.sha256();n=0
        for block in iter(lambda:src.read(1<<20),b""):
            n+=len(block);h.update(block);out.write(block)
    need(n==cfg["original_archive_bytes"] and h.hexdigest()==cfg["original_archive_sha256"],"Retained original ZIP differs")
compressed=ROOT/"original-lake.tar.zst"
with zipfile.ZipFile(archive) as z:
    found=[x for x in z.infolist() if x.filename=="lake.tar.zst"]
    need(len(found)==1 and not found[0].is_dir(),"Compressed member absent or ambiguous")
    with z.open(found[0]) as src, compressed.open("xb") as out:
        shutil.copyfileobj(src,out,1<<20)
need(compressed.stat().st_size==cfg["compressed_archive"]["bytes"],"Compressed archive length differs")
h=hashlib.sha256()
with compressed.open("rb") as f:
    for chunk in iter(lambda:f.read(1<<20),b""): h.update(chunk)
need(h.hexdigest()==cfg["compressed_archive"]["sha256"],"Compressed archive digest differs")
target=set(cfg["targets"]); material={}
process=subprocess.Popen(["zstd","-q","-d","-c",str(compressed)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
try:
    with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
        for member in tar:
            if member.name not in target: continue
            need(member.name not in material and member.isfile(),"Requested member repeated or nonregular")
            p=cfg["targets"][member.name]
            need(member.size==p["bytes"],"Requested member size differs")
            with tar.extractfile(member) as f: data=f.read(member.size+1)
            need(len(data)==p["bytes"] and sha(data)==p["sha256"],"Requested member bytes differ")
            material[member.name]=data
            if set(material)==target: break
finally:
    if process.poll() is None: process.kill()
    process.wait()
need(set(material)==target,"Both original object members are required")
stem=".lake/build/lib/lean/"+cfg["module"].replace(".","/")
h=hashlib.sha256(cfg["toolchain"].strip().encode())
h.update(material[stem+".olean"]);h.update(material[stem+".trace"])
dest=ROOT/"original-object";dest.mkdir()
for suffix in (".olean",".trace"):
    (dest/("Terminal32FourFifteenBound"+suffix)).write_bytes(material[stem+suffix])
result={"schema":"p196-one-original-object-key-derivation-v1",
 "status":"ACTUAL_KEY_DERIVED_FROM_AUTHENTICATED_ORIGINAL_TWO_MEMBERS",
 "input_sha256":sha(raw),"source_commit":cfg["source_commit"],"retention_commit":cfg["retention_commit"],
 "original_artifact_id":cfg["original_artifact_id"],"existing_connector_file_id":cfg["existing_connector_file_id"],
 "module":cfg["module"],"actual_object_key":h.hexdigest(),"source_sha256":cfg["source_pin"]["sha256"],
 "olean_sha256":sha(material[stem+".olean"]),"trace_sha256":sha(material[stem+".trace"]),
 "original_output_pins":cfg["targets"],"resource_receipt":cfg["resource_receipt"],
 "actual_compile_seconds":cfg["actual_compile_seconds"],
 "retention_artifact_id":cfg["retention_copy"]["artifact_id"],
 "retention_copy_transfer_count":1,"original_github_artifact_downloads":0,
 "target_original_members_read":2,"broad_original_inner_audit_repeated":False,
 "compiler_calls":0,"replay_calls":0,"cache_installs":0,"ledger_writes":0,
 "accepted_key_claimed":False,"mathematical_acceptance_inferred":False}
(ROOT/"RESULT.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps(result,sort_keys=True))
