from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent;J=lambda n:json.loads((R/n).read_text())
a=J("AUTHOR_FINAL_SOURCE_READBACK.json");b=J("IMMUTABLE_CURRENT_BINDING.json");tree=J("ACTUAL_FINAL_PACKET_TREE.json");cd=J("ACTUAL_CONTEXT_COMMIT_DELTA.json");checks=[]
def ck(n,x):checks.append({"name":n,"passed":bool(x)})
raw=(R/"AUTHOR_FINAL_SOURCE_READBACK.json").read_bytes()
ck("complete author readback identity",len(raw)==65908 and hashlib.sha256(raw).hexdigest()=="4dce90b04e5d8dbb0ebe1bc60c52434b5e66154de509d18c9c264d4c8ce389ff")
ck("gate actual91 identities agree",a["gate"]["actual_leaf_count"]==91 and {x["path"]:(x["sha"],x["mode"],x["size"]) for x in a["gate"]["actual_rows"]}=={x["path"]:(x["sha"],x["mode"],x["size"]) for x in tree["tree"] if x["type"]=="blob"})
ck("gate whole19 plus72 and no outside changes",a["full_body_coverage"]["gate"]=={"fresh":19,"exact_prior":72,"total":91} and a["gate"]["outside_comparisons"]==[True,True,True] and a["gate"]["exact_delta"]=={"added":19,"modified":0,"deleted":0})
r=b["context"]["root"]+"/";rows={x["filename"][len(r):]:x["sha"] for x in cd["files"]}
ck("context actual23 identities agree",a["context"]["actual_leaf_count"]==23 and {x["path"]:x["sha"] for x in a["context"]["actual_rows"]}==rows)
ck("context whole9 plus14 and no outside changes",a["full_body_coverage"]["context"]=={"fresh":9,"exact_current_gate":14,"total":23} and a["context"]["outside_comparisons"]==[True,True,True] and a["context"]["exact_delta"]=={"added":23,"modified":0,"deleted":0})
ck("author current reports and no repeated prior context",a["gate"]["author_checks"]==218 and a["context"]["current_author_checks"]==30 and a["context"]["historical_context48_rerun"] is False)
ck("no activation or native originals",a["no_activation"] is True and a["no_native_or_original_calls"] is True and a["gate"]["native_executions"]==a["gate"]["original_verifier_executions"]==0)
def treehash(paths):
    entries={}
    for p,sha in paths.items():
        first,sep,rest=p.partition("/")
        if sep:entries.setdefault(first,{})[rest]=sha
        else:entries[first]=sha
    rows=[]
    for n,v in entries.items():rows.append((n,"40000" if isinstance(v,dict) else "100644",treehash(v) if isinstance(v,dict) else v))
    data=b"".join(mode.encode()+b" "+n.encode()+b"\0"+bytes.fromhex(sha) for n,mode,sha in sorted(rows,key=lambda x:x[0].encode()+(b"/" if x[1]=="40000" else b"")))
    return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
ck("context actual23 reconstruct immutable packet",treehash(rows)==b["context"]["packet_tree"])
report={"schema":1,"check_count":len(checks),"failed":[x for x in checks if not x["passed"]],"checks":checks,"historical_suites_reexecuted":0}
(R/"LATE_PUBLICATION_READBACK_BINDINGS.json").write_text(json.dumps(report,indent=2)+"\n")
assert not report["failed"],report["failed"]
b["verification"]["late_author_readback_checks"]=len(checks);b["verification"]["late_author_readback"]=report
b["verification"]["author_readback"]={"commit":"8c73177e3537e16969d3c1e0110d0bed363b75df","root":"research/checkpoints/f86-middle-eleven-twelve-through-seventeen-native-readback-20261225","file":"SOURCE_READBACK.json","bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
(R/"IMMUTABLE_CURRENT_BINDING.json").write_text(json.dumps(b,indent=2)+"\n")
print(json.dumps({"late_bindings":len(checks),"failed":report["failed"]}))
