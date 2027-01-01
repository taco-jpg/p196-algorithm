import base64, hashlib, json, os, re, stat, sys
from pathlib import Path, PurePosixPath
ROOT=Path(sys.argv[1]).absolute()
FILE_MAX=4194304
WIRE_MAX=8388608
CHUNK=16384
MAX_FILES=128
PREFIX="PUBLIC_CANONICAL52_COMPLETE_DIAGNOSTICS "
def need(value,label):
    if not value:raise ValueError(label)
def strict(raw):
    def pairs(items):
        out={}
        for k,v in items:
            need(k not in out,"Duplicate diagnostic JSON key");out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)))
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def same_pin(actual,expected):
    return (type(expected) is dict and set(expected)=={"bytes","sha256","git_blob"}
            and type(expected["bytes"]) is int and expected["bytes"]>=0
            and type(expected["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",expected["sha256"]) is not None
            and type(expected["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",expected["git_blob"]) is not None
            and actual==expected)
def read_file(name):
    need(type(name) is str and name and PurePosixPath(name).as_posix()==name
         and not name.startswith("/") and not any(x in ("",".","..") for x in name.split("/")),"Exact diagnostic relative path")
    path=ROOT/name
    need(not any(p.is_symlink() for p in [path,*path.parents]),"No diagnostic symlink")
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC)
    try:
        first=os.fstat(fd)
        need(stat.S_ISREG(first.st_mode) and first.st_size<=FILE_MAX,"Bounded regular diagnostic file")
        chunks=[];size=0
        while True:
            block=os.read(fd,65536)
            if not block:break
            size+=len(block);need(size<=FILE_MAX,"Diagnostic file grew beyond limit");chunks.append(block)
        last=os.fstat(fd);current=path.lstat()
        fields=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
        need(fields(first)==fields(last)==fields(current) and size==first.st_size,"Stable whole diagnostic file")
        return b"".join(chunks)
    finally:os.close(fd)
need(ROOT.is_dir() and not any(p.is_symlink() for p in [ROOT,*ROOT.parents]),"Ordinary existing evidence root")
required=["execution.json","owned-cases.json"]
optional=["driver-error.txt","native/delta-verification.json","native/native-build-capture.json"]
selected=required+optional
missing=[];records={};execution=None
try:
    records["execution.json"]=read_file("execution.json");execution=strict(records["execution.json"])
    need(type(execution) is dict,"Typed execution report")
except FileNotFoundError:missing.append("execution.json")
if execution is not None:
    phases=execution.get("phases",[])
    need(type(phases) is list and len(phases)<=4096,"Finite original phase list")
    for i,row in enumerate(phases):
        need(type(row) is dict and type(row.get("name")) is str and type(row.get("receipt")) is str,"Typed phase row")
        if row["name"] in ("owned-cases","literal-changed-verifier") or row.get("status")!="PASSED" or i==len(phases)-1:
            receipt=row["receipt"]
            need(re.fullmatch(r"phases/[0-9]{3,6}-[A-Za-z0-9-]+/receipt\.json",receipt),"Exact selected phase receipt")
            parent=receipt.rsplit("/",1)[0];required.extend([receipt,parent+"/stdout.log",parent+"/stderr.log"])
selected=list(dict.fromkeys(required+optional))
need(len(selected)<=MAX_FILES,"Finite selected diagnostic files")
for name in selected:
    if name in records or name in missing:continue
    try:
        records[name]=read_file(name)
        need(sum(len(v) for v in records.values())<=WIRE_MAX,"Complete raw diagnostics exceed the finite budget")
    except FileNotFoundError:missing.append(name)
if execution is not None:
    for row in execution.get("phases",[]):
        name=row["receipt"]
        if name not in records:continue
        need(same_pin(pin(records[name]),row["identity"]),"Original execution/phase whole identity")
        receipt=strict(records[name]);parent=name.rsplit("/",1)[0]
        for stream in ("stdout","stderr"):
            target=parent+"/"+stream+".log"
            if target in records:
                expected={k:receipt["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
                need(same_pin(pin(records[target]),expected),"Original phase/stream whole identity")
    if "owned-cases.json" in records and "owned_cases" in execution:
        need(same_pin(pin(records["owned-cases.json"]),execution["owned_cases"]),"Original execution/cases identity")
EXPECTED_METHODS=["test01_complete_literal_profile","test02_duplicate_source_owner","test03_missing_transitive_supplier","test04_dependency_order_is_exact","test05_four_key_physical_tuple","test06_duplicate_public_declaration","test07_registry_endpoint_coverage","test08_exact_root_binding_shape","test09_missing_actual_authority_is_refused","test10_boolean_file_count_is_refused","test11_wrong_native_tree_is_refused","test12_complete_native_tree_parser","test13_symlink_native_input_is_refused","test14_path_traversal_is_refused","test15_complete_additive_native_transition","test16_changed_old_native_leaf_is_refused","test17_extra_native_input_is_refused","test18_exact_transitive_graph","test19_unknown_import_is_refused","test20_old_module_importing_new_source_is_refused","test21_changed_verifier_requires_fresh_all33","test22_exact_one_compile_per_closure_module","test23_changed_replay_object_is_refused","test24_literal_type_queries_and_owned_runtime_children"]
case_domain=None
if "owned-cases.json" in records:
    cases=strict(records["owned-cases.json"])
    case_domain=(type(cases) is dict and cases.get("schema")=="p196.public-canonical-delta.owned-cases.v1"
                 and cases.get("methods")==EXPECTED_METHODS and type(cases.get("expected")) is int
                 and cases["expected"]==24)
manifest={"schema":"p196.public-canonical52.complete-selected-diagnostics.v1",
          "selected_files":selected,"missing_files":missing,"required_missing":[n for n in missing if n in required],
          "files":{name:pin(raw) for name,raw in sorted(records.items())},
          "file_count":len(records),"whole_original_bytes":sum(len(v) for v in records.values()),
          "selection":"execution, exact24 cases, optional error/report/capture, owned-case and changed-verifier phases, every failed phase, final phase",
          "exact24_method_domain":case_domain,"per_file_bound":FILE_MAX,"encoded_output_bound":WIRE_MAX,
          "native_acceptance":False,"original_endpoint_requests":0}
frames=[{"kind":"manifest","manifest":manifest}]
for name,raw in sorted(records.items()):
    parts=[raw[i:i+CHUNK] for i in range(0,len(raw),CHUNK)]
    frames.append({"kind":"file","path":name,"whole":pin(raw),"chunks":len(parts),"encoding":"base64"})
    for number,part in enumerate(parts):
        frames.append({"kind":"chunk","path":name,"index":number,"byte_offset":number*CHUNK,
                       "bytes":len(part),"base64":base64.b64encode(part).decode("ascii")})
    frames.append({"kind":"end","path":name,"whole":pin(raw),"complete":True})
frames.append({"kind":"complete","manifest_identity":pin((json.dumps(manifest,sort_keys=True,separators=(",",":"))+"\n").encode()),
               "file_count":len(records),"truncation":False,"missing_files":missing,"native_acceptance":False})
wire=[(PREFIX+json.dumps(row,sort_keys=True,separators=(",",":"),ensure_ascii=True)+"\n").encode("ascii") for row in frames]
need(sum(len(row) for row in wire)<=WIRE_MAX,"Complete selected diagnostics exceed the wire budget; original artifact remains retained")
for row in wire:sys.stdout.buffer.write(row)
sys.stdout.buffer.flush()
if manifest["required_missing"] or case_domain is not True:sys.exit(1)
