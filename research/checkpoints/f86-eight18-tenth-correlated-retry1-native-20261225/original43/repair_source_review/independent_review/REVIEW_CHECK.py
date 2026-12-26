#!/usr/bin/env python3
"""Data-only source review. Never imports or executes project, Lean, model, or controller code."""
import hashlib, json, pathlib, re, stat, sys

packet=pathlib.Path(sys.argv[1])
inputs=json.loads(pathlib.Path(sys.argv[2]).read_text())
output=pathlib.Path(sys.argv[3])
checks=[]
def check(name, value):
    checks.append({"check":name,"pass":bool(value)})
    if not value: raise AssertionError(name)
def pins(data):
    if isinstance(data,str): data=data.encode()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def read(name): return (packet/name).read_text()
def parse(name): return json.loads(read(name))
def git_tree(records):
    root={}
    for path,record in records.items():
        d=root
        names=path.split("/")
        for name in names[:-1]: d=d.setdefault(name,{})
        d[names[-1]]=(record["mode"],record["git_blob_sha1"])
    def go(node):
        data=b""
        for name,value in sorted(node.items(),key=lambda pair:(pair[0]+("/" if isinstance(pair[1],dict) else "")).encode()):
            mode,sha=("40000",go(value)) if isinstance(value,dict) else value
            data+=mode.encode()+b" "+name.encode()+b"\0"+bytes.fromhex(sha)
        return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
    return go(root)
current=inputs["current"]
actual=sorted(p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file())
check("actual file list exactly 57 authenticated files",actual==sorted(current) and len(actual)==57)
check("no transfer-private file",not any("TRANSFER_PRIVATE" in p for p in actual))
bindings={}
for name in actual:
    path=packet/name; data=path.read_bytes(); got=pins(data); expected=current[name]
    check("full body bytes/hash/blob: "+name,all(got[k]==expected[k] for k in got))
    check("current local regular mode0644: "+name,stat.S_ISREG(path.lstat().st_mode) and stat.S_IMODE(path.lstat().st_mode)==0o644)
    bindings[name]={**got,"git_mode":"100644","local_mode":"0644"}
check("Git tree algorithm matches actual initial recursive tree",git_tree(inputs["initial"])==inputs["tree"]["initial"])
check("current Git directory matches complete reconstructed tree",git_tree(current)==inputs["tree"]["current"])
changed=[p for p in actual if current[p]!=inputs["initial"][p]]
check("metadata child exactly four changed paths",set(changed)=={"ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","SOURCE_REUSE.json","SOURCE_MANIFEST.json"})
for row in inputs["metadata_changed"]:
    check("actual compare binding: "+row["path"],row["status"]=="modified" and current[row["path"]]["git_blob_sha1"]==row["sha"])
for p in actual:
    if p not in changed: check("metadata child preserved complete body: "+p,current[p]==inputs["initial"][p])
manifest=parse("SOURCE_MANIFEST.json")
check("manifest exact root exclusion",manifest["excluded"]==["SOURCE_MANIFEST.json"])
check("manifest exact56 entries",set(manifest["files"])==set(actual)-{"SOURCE_MANIFEST.json"})
for p,r in manifest["files"].items():
    check("manifest binding: "+p,all(r[k]==current[p][k] for k in ("bytes","sha256","git_blob_sha1")))
source=read("draft/OuterElevenTenEightFourNineEighteen.lean.txt")
audit=read("draft/ImportedAudit.lean.txt")
old=read("original_source_packet/draft/OuterElevenTenEightFourNineEighteen.lean.txt")
delta=parse("PROOF_DELTA.json")
check("new source exact declared authority",pins(source)==delta["source"])
check("old source exact actual failed authority",pins(old)==delta["original"])
check("audit exact authority",pins(audit)==delta["audit"])
forward=old
for i,row in enumerate(delta["exact_groups"]):
    check("forward unique proof span "+str(i),forward.count(row["before"])==1)
    forward=forward.replace(row["before"],row["after"],1)
check("four spans reproduce whole new source",forward==source)
inverse=source
for i in reversed(range(len(delta["exact_groups"]))):
    row=delta["exact_groups"][i]
    check("inverse unique proof span "+str(i),inverse.count(row["after"])==1)
    inverse=inverse.replace(row["after"],row["before"],1)
check("four inverse spans reproduce whole failed source",inverse==old)
decl=re.compile(r"(?m)^(?:private )?(?:theorem|abbrev|def) ([A-Za-z0-9_]+)\b")
def declarations(text):
    ms=list(decl.finditer(text));result={}
    for i,m in enumerate(ms):
        full=text[m.start():ms[i+1].start() if i+1<len(ms) else len(text)]
        result[m.group(1)]={"header":full.split(":=",1)[0],"full":full}
    return result
ds=declarations(source);do=declarations(old)
check("exact38 declarations and same names",len(ds)==38 and set(ds)==set(do))
changed_proofs=[]
for name,row in ds.items():
    check("unchanged declaration header: "+name,row["header"]==do[name]["header"])
    if row["full"]!=do[name]["full"]: changed_proofs.append(name)
check("only two private proofs changed",changed_proofs==["a9_cases","future_seven_impossible"])
check("single full predicate unchanged",ds["TailCases"]["full"]==do["TailCases"]["full"])
name="actual196_0001000_ten_eight_four_nine_eighteen"
public=source[source.index("theorem "+name):]
check("full original public proof suffix unchanged",public==old[old.index("theorem "+name):])
literal=public.split("theorem "+name,1)[1].split(" := by",1)[0]
auditliteral=audit.split("example",1)[1].split(" := by",1)[0]
types=parse("PUBLIC_TYPES.json")
check("literal full audit equality",literal==auditliteral==types["literal_full_type"])
check("literal fulltype2330 and exact hash",len(literal.encode())==2330 and pins(literal)["sha256"]=="69216d5077241aa1a9d79976db8342aa711817660ca707b2c655e5c7c588c119")
check("full audit unchanged from original",audit==read("original_source_packet/draft/ImportedAudit.lean.txt"))
check("original17 binders and14 telescope premises",types["original_binders"]==17 and types["original_premises"]==14 and len(re.findall(r"\([A-Za-z0-9_]+ :",types["original_binder_prefix"]))==17)
check("all options unchanged",re.findall(r"(?m)^set_option .*$",source)==re.findall(r"(?m)^set_option .*$",old))
check("all imports unchanged",re.findall(r"(?m)^import .*$",source)==re.findall(r"(?m)^import .*$",old))
check("only accepted49 direct import",re.findall(r"(?m)^import (.*)$",source)==["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"])
check("no admission or native evaluation token",not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b",source))
check("no declaration or implicit finite instance change",len(ds)==len(do) and "instance" not in source)
ep=parse("ENDPOINTS.json")["endpoints"][0]
graph=parse("EXACT_SOURCE_CLOSURE.json")
check("current endpoint source/audit authority",ep["source_sha256"]==pins(source)["sha256"] and ep["audit_sha256"]==pins(audit)["sha256"])
check("current endpoint type authority",ep["type_sha256"]==pins(literal)["sha256"])
check("current graph selected source authority",graph["nodes"][43]["source_sha256"]==pins(source)["sha256"] and graph["nodes"][43]["object_sha256"] is None)
check("current graph43accepted44nodes80project5Std",graph["accepted_inputs"]==43 and len(graph["nodes"])==44 and len(graph["project_edges"])==80 and len(graph["standard_edges"])==5)
initialep=json.loads(inputs["initial_metadata"]["ENDPOINTS.json"])
initialg=json.loads(inputs["initial_metadata"]["EXACT_SOURCE_CLOSURE.json"])
check("initial stale endpoint was actual original source hash",initialep["endpoints"][0]["source_sha256"]==pins(old)["sha256"])
check("initial stale target node was actual original source hash",initialg["nodes"][43]["source_sha256"]==pins(old)["sha256"])
fixedep=json.loads(inputs["initial_metadata"]["ENDPOINTS.json"]);fixedep["endpoints"][0]["source_sha256"]=pins(source)["sha256"]
fixedg=json.loads(inputs["initial_metadata"]["EXACT_SOURCE_CLOSURE.json"]);fixedg["nodes"][43]["source_sha256"]=pins(source)["sha256"]
check("endpoint child correction only one value",fixedep==parse("ENDPOINTS.json"))
check("graph child correction only one value",fixedg==graph)
reuse=parse("SOURCE_REUSE.json")
check("reuse binds current complete closure",reuse["exact_closure"]==pins(read("EXACT_SOURCE_CLOSURE.json")))
fixedreuse=json.loads(inputs["initial_metadata"]["SOURCE_REUSE.json"]);fixedreuse["exact_closure"]=pins(read("EXACT_SOURCE_CLOSURE.json"))
check("reuse child correction only dependent binding",fixedreuse==reuse)
accepted=parse("ACCEPTED_INPUTS43.json");native=json.loads(inputs["native_accepted43"])
check("accepted43 records count",len(accepted["imports"])==len(native["imports"])==43)
for i,(a,n) in enumerate(zip(accepted["imports"],native["imports"])):
    check("whole accepted source/object/trace/key/mode record: "+str(i),a==n)
check("providers exact actual original native boundary",accepted["providers"]==native["providers"])
for key in set(accepted)|set(native):
    if key not in ("enabled","purpose"):
        check("accepted manifest unchanged field: "+key,accepted.get(key)==native.get(key))
check("source manifest disabled historical status",accepted["enabled"] is False and native["enabled"] is True)
for p in actual:
    if p.startswith("original_source_packet/"):
        check("complete original35 packet retained: "+p,current[p]==inputs["initial"][p])
check("complete35 original source bodies retained",sum(p.startswith("original_source_packet/") for p in actual)==35)
check("author first-freeze script retained as history",current["authoring/freeze_packet.py"]==inputs["initial"]["authoring/freeze_packet.py"])
check("unchanged original genuine source review",pins(read("original_review/INDEPENDENT_SOURCE_REVIEW.json"))==inputs["reference_bindings"]["prior_review"])
log=read("original_failure/OuterElevenTenEightFourNineEighteen.compile.log")
check("exact original failure log authority",pins(log)["sha256"]=="4d073bcbd37fc11eacb98916cb2a748a97bbfc5f4b016e5e5a6548ef69c6c46c")
errors=re.findall(r"OuterElevenTenEightFourNineEighteen\.lean:(\d+):(\d+): error:",log)
check("exact11 original diagnostics at four locations",len(errors)==11 and set(int(x[0]) for x in errors)=={83,426,444,461})
check("error-recovery sorryAx explicitly present", "sorryAx" in log)
check("original run whole body matches authentic receipt",pins(read("original_failure/run.json"))==inputs["reference_bindings"]["run"])
result={"schema":1,"status":"PASS_DATA_ONLY_SOURCE_BINDINGS","check_count":len(checks),"all_pass":all(x["pass"] for x in checks),"checks":checks,"files":bindings,
        "metadata_child_changes":changed,"current_packet_tree":git_tree(current),
        "literal_full_type":{"bytes":len(literal.encode()),"sha256":pins(literal)["sha256"],"text":literal},
        "declaration_headers":{n:r["header"] for n,r in ds.items()},
        "actions":{"Lean":0,"controller":0,"project_helper":0,"model_evaluation":0,"provider_acquisition":0,"artifact_acquisition":0,"ref_mutation":0}}
output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"check_count":len(checks),"all_pass":result["all_pass"],"files":len(bindings),"output":str(output)}))
