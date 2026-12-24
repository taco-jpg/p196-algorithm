#!/usr/bin/env python3
"""Package original OuterThree acceptance evidence without native proof commands."""
from pathlib import Path
import argparse, hashlib, io, json, zipfile

def digest(b): return hashlib.sha256(b).hexdigest()
def gitblob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def write_json(p,x): p.write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--artifact",type=Path,required=True)
    ap.add_argument("--binding",type=Path,required=True)
    ap.add_argument("--output",type=Path,required=True)
    a=ap.parse_args()
    binding=json.loads(a.binding.read_bytes());raw=a.artifact.read_bytes()
    assert binding["status"]=="READ_ONLY_ORIGINAL_ARTIFACT_BINDING_PASS"
    assert binding["new_modules"]==1 and binding["new_endpoints"]==4 and binding["actual_native_stages"]==3
    assert binding["artifact_sha256"]==digest(raw) and binding["artifact_bytes"]==len(raw)
    z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
    names=z.namelist()
    def get(s):
        hits=[n for n in names if n==s or n.endswith("/"+s)]
        assert len(hits)==1,(s,hits)
        return z.read(hits[0])
    root="r17-three-outer-run";base=root+"/modules/00-OuterThreeBound"
    row=binding["modules"][0];m=row["module"];stem=m.replace(".","/")
    a.output.mkdir(parents=True,exist_ok=True)
    files={}
    for ext in [".lean",".olean"]: files[stem+ext]=get(root+"/work/"+stem+ext)
    files["ImportedAudit.lean"]=get(root+"/work/OuterThreeBoundAudit.lean")
    files["result.json"]=get(base+"/result.json")
    for stage in ["compile","replay","audit"]:
        for ext in [".json",".log"]: files["evidence/"+stage+ext]=get(base+"/evidence/"+stage+ext)
    files["evidence/dependency-reuse.json"]=get(base+"/evidence/dependency-reuse.json")
    for n in ["before.json","after.json","control.json","runtime-hydration.json"]:
        files["original-"+n]=get(root+"/"+n)
    files["ORIGIN.json"]=a.binding.read_bytes()
    out=io.BytesIO()
    with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as pz:
        for name,b in sorted(files.items()):
            zi=zipfile.ZipInfo(name,(1980,1,1,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16
            pz.writestr(zi,b)
    portable=out.getvalue()
    (a.output/"accepted-outer-three-products.zip").write_bytes(portable)
    manifest={
      "format":"portable exact original members plus identified ORIGIN metadata",
      "source_commit":binding["source_commit"],"run_id":binding["run_id"],"job_id":binding["job_id"],
      "archive_sha256":digest(portable),"archive_bytes":len(portable),"git_blob":gitblob(portable),
      "files":{n:{"bytes":len(b),"sha256":digest(b)} for n,b in sorted(files.items())},
      "native_commands":0,"fabricated_traces":0}
    write_json(a.output/"accepted-outer-three-manifest.json",manifest)
    original={"artifact_id":binding["artifact_id"],"run_id":binding["run_id"],"job_id":binding["job_id"],
      "source_commit":binding["source_commit"],"sha256":digest(raw),"bytes":len(raw),"members":len(names),
      "git_blob":gitblob(raw),"crc_check":"PASS"}
    write_json(a.output/"original-artifact-manifest.json",original)
    print(json.dumps({"status":"PACKAGED_ORIGINAL_ACCEPTED_OUTER_THREE","original":original,
       "portable_bytes":len(portable),"portable_sha256":digest(portable),"portable_git_blob":gitblob(portable),
       "portable_members":len(files),"native_commands":0},sort_keys=True))
if __name__=="__main__": main()
