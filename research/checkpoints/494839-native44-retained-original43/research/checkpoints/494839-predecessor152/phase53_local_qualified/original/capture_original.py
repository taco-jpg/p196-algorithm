import base64
import gzip
import hashlib
import json
from pathlib import Path
import re

ROOT=Path("/workspace/scratch/494839441414/frontier_phase53_saved_projection/local_qualified_01")

def pin(b):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),
            "bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}

def read(name):
    p=ROOT/name
    return p.read_bytes()

def emit(name,v):
    t=json.dumps(v,indent=2,sort_keys=True)+"\n"
    with (ROOT/name).open("x",encoding="utf-8") as f:
        f.write(t)
    return pin(t.encode())

cfg=json.loads(read("BOUNDARY.json"))
run=json.loads(read("EXECUTION.json"))
assert run["returncode"]==0 and run["status"]=="LOCAL_QUALIFIED_COMPILER_PASS"
assert run["invocation_count"]==1 and run["source_unchanged"]
out=read("STDOUT.txt")
err=read("STDERR.txt")
assert pin(out)==run["stdout"] and pin(err)==run["stderr"] and err==b""
pattern=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",re.S)
text=out.decode("utf-8")
matches=list(pattern.finditer(text))
assert len(matches)==5
assert pattern.sub("",text).strip()==""
records=[]
for m, expected in zip(matches,cfg["expected_axiom_names"],strict=True):
    assert m.group(1)==expected
    axioms=[x.strip() for x in m.group(2).split(",") if x.strip()]
    assert axioms==["propext","Quot.sound"]
    records.append({"declaration":expected,"axioms":axioms,"raw_print":m.group(0)})
for name in ["TOOLCHAIN.pre.json","TOOLCHAIN.post.json"]:
    assert json.loads(read(name))["status"]=="ALL_OBSERVED_ENTRIES_EXACT"
audit={"schema":"P196.phase53-projection-original-axiom-audit.v1",
       "status":"PASS_FIVE_EXACT_PRINTS_STANDARD_TWO_AXIOMS",
       "source":cfg["source"],"execution":pin(read("EXECUTION.json")),
       "stdout":pin(out),"stderr":pin(err),"records":records,
       "print_count":5,"sorryAx":False,"additional_output":False,
       "native_invocations":1,"qualification":cfg["qualification"]}
audit_pin=emit("AXIOM_AUDIT.json",audit)
raw=read("Terminal53SavedProjectionNoNewFour.olean")
assert pin(raw)==run["object"]
packed=gzip.compress(raw,compresslevel=9,mtime=0)
assert gzip.decompress(packed)==raw
with (ROOT/"Terminal53SavedProjectionNoNewFour.olean.gz").open("xb") as f:
    f.write(packed)
envelope={"schema":"P196.original-local-qualified-object-envelope.v1",
          "status":"ORIGINAL_FIRST_INVOCATION_OBJECT_ALL_BYTES_RETAINED",
          "module":cfg["source"]["module"],"source":cfg["source"],
          "execution":pin(read("EXECUTION.json")),"original_execution":pin(read("EXECUTION.original.json")),
          "axiom_audit":audit_pin,"stdout":pin(out),"stderr":pin(err),
          "raw_object":pin(raw),"encoding":"gzip+base64","gzip":pin(packed),
          "data":base64.b64encode(packed).decode("ascii"),
          "gzip_mtime":0,"raw_roundtrip_verified":True,"qualification":cfg["qualification"],
          "original_object_path":str(ROOT/"Terminal53SavedProjectionNoNewFour.olean"),
          "recompilation_for_capture":False}
env_pin=emit("ORIGINAL_OBJECT.json",envelope)
names=["BOUNDARY.json","run_projection.py","ISSUE_LEASE.json",
       "Terminal53SavedProjectionNoNewFour.lean","TOOLCHAIN.pre.json",
       "STARTED.json","PROCESS.json","STDOUT.txt","STDERR.txt",
       "EXECUTION.original.json","EXECUTION.json","TOOLCHAIN.post.json",
       "AXIOM_AUDIT.json","ORIGINAL_OBJECT.json","capture_original.py"]
files=[{"path":n,**pin(read(n))} for n in names]
result={"schema":"P196.phase53-projection-local-qualified-result.v1",
        "status":"LOCAL_QUALIFIED_FIRST_PASS","source":cfg["source"],
        "wall_seconds":run["wall_seconds"],"resource_usage":run["resource_usage"],
        "original_execution":pin(read("EXECUTION.original.json")),
        "execution":pin(read("EXECUTION.json")),"axiom_audit":audit_pin,
        "object_envelope":env_pin,"raw_object":pin(raw),"gzip":pin(packed),
        "qualified_toolchain_observation":cfg["toolchain_observation"],
        "qualification":cfg["qualification"],"source_changes":0,
        "subject_invocations":1,"native_failures":0,"model_invocations":0,
        "historical_projection_compile":False,"files":files}
rp=emit("RESULT.json",result)
print(json.dumps({"result":rp,"source":cfg["source"],"run_seconds":run["wall_seconds"],
                  "raw_object":pin(raw),"envelope":env_pin,"gzip":pin(packed),
                  "axiom_audit":audit_pin,"files":files},sort_keys=True))
