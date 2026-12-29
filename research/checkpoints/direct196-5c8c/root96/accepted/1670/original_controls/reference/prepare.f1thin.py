#!/usr/bin/env python3
"""Prepare the reviewed F1 thin target from exact accepted bytes; no proof execution."""
from pathlib import Path
import hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
EXPECTED_ROOT=Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-fifth-one-sixteen-thirteen-native-recovery-v1")
R=W/"stage"
NAME="P196.Direct196Overflow.BFifthOneSixteenThirteenReturn"
CURRENT="P196.Direct196Overflow.BSixteenThirteenEightPlusReturn"
LATE=("P196.Direct196Overflow.BFifteenThreeFivePlusReturn","P196.Direct196Overflow.BForbiddenEightTwoPair",CURRENT)
ACTIONS=("strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit")
EXTRA_ROOT=Path("/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc")
BASE_ROOT=Path("/workspace/library-files/p196-root94-provider-recovery-5c8c105226cc/stage")
RT_ROOT=Path("/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc")
REPORT={"bytes":324367,"sha256":"fe45d48b2e13a7e7374e561d764b8326f0059702cc5d7d7a38f1006232f3d459","git_blob":"817cfd398c20fed3f061237766cfee5f4357009b"}
RUNTIME={"bytes":525685,"sha256":"8ba3eb72dabbac0b0c2ad860f3621f5c13227e6a88e038b9739b6f2c056ac75a","git_blob":"3c34fef95383fd01922d97af39674c895d4b2daa"}
MANIFEST={"bytes":998707,"sha256":"0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283","git_blob":"d392341c9f9b15cef158bac0b339345a934ddbd8"}
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def normal(p):return dict(bytes=p["bytes"],sha256=p["sha256"],git_blob=p.get("git_blob",p.get("blob")))
def exact(b,p):need(dig(b)==normal(p),"complete identity differs")
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def rec(p):return dict(relative_path=str(Path(p).relative_to(W)),**dig(Path(p).read_bytes()))
def owned(p):
    p=Path(p)
    need(p.is_absolute() and p!=W and p.is_relative_to(W),"write outside owned scope")
    need(not any(q.is_symlink() for q in (p,*p.parents) if q==W or q.is_relative_to(W)),"symbolic owned path")
    return p
def put(p,b):
    p=owned(p);p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(p.is_file() and p.read_bytes()==b,"preparation collision: "+str(p))
    else:p.write_bytes(b)
def js(p,o):put(p,(json.dumps(o,indent=2)+"\n").encode())
def cp(p,q,expected):
    p=Path(p);q=owned(q)
    need(p.is_file() and not p.is_symlink(),"actual input is not a regular file: "+str(p))
    b=p.read_bytes();exact(b,expected);put(q,b);exact(q.read_bytes(),expected)
def rel(n,k):return ("sources/" if k=="source" else "lib/")+n.replace(".","/")+(".lean" if k=="source" else ".olean")
def parsed(path):return json.loads(Path(path).read_bytes())
need(W==EXPECTED_ROOT and not W.is_symlink(),"fixed owned destination differs")
need(not (W/"controls/manifest.json").exists() and not (R/"attempts").exists() and not (R/"accepted.json").exists(),"new scope is sealed or invoked")
capsule=parsed(W/"capsule_inputs.json")
for e in capsule["files"]:exact((W/e["relative_path"]).read_bytes(),e)
P=parsed(W/"input/providers.json");P0=parsed(W/"input/base140.json")
P120=parsed(W/"input/baseline120.json");OLD=parsed(W/"input/original84.json")
PORT=parsed(W/"input/portable136.json");origins=parsed(W/"input/provider_origins.json")["providers"]
need(len(P["providers"])==132 and set(P["providers"])-set(P0["providers"])==set(LATE),"fixed132 selection differs")
need(all(p==P0["providers"][n] for n,p in P["providers"].items() if n not in LATE),"old129 provider records differ")
need(P["topological_order"]==[n for n in P0["topological_order"] if n in P["providers"]]+list(LATE),"provider order differs")
need(set(origins)==set(P["providers"]),"actual origin selection differs")
cp(BASE_ROOT/"restoration_result_001.json",W/"input/provider_restoration_result.json",REPORT)
cp(RT_ROOT/"runtime_recovery_receipt.json",W/"input/runtime_recovery_report.json",RUNTIME)
cp(RT_ROOT/"official/runtime_manifest.json",W/"input/runtime_manifest.json",MANIFEST)
rt=parsed(W/"input/runtime_recovery_report.json")
restored=[]
for n in P["topological_order"]:
    p=P["providers"][n];origin=origins[n]
    need(origin["imports"]==p["imports"],"origin imports differ")
    if n!=CURRENT:
        need(n in PORT["providers"] and PORT["providers"][n]["imports"]==p["imports"],"portable136 member differs")
        for k in ("source","object"):need(normal(PORT["providers"][n][k])==normal(origin[k])==normal(p[k]),"portable tuple differs")
    row=dict(module=n,local={})
    for kind in ("source","object"):
        need(normal(origin[kind])==normal(p[kind]),"selected origin tuple differs")
        original=Path(origin[kind]["path"]);dest=R/rel(n,kind);cp(original,dest,p[kind])
        row["local"][kind]=dict(origin=pin(original),selected=pin(dest))
    need(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",(R/rel(n,"source")).read_text(),re.M)==p["imports"],"whole provider source imports differ")
    restored.append(row)
js(R/"restoration.json",dict(schema="p196.fifth-one132.scope-copy.v1",status="EXACT_ACCEPTED_BYTES_NO_NATIVE",provider_count=132,records=restored,accepted_rebuilds=0,accepted_replays=0))
selection=parsed(W/"input/retained_native_manifest.json")
need(len(selection["providers"])==4 and CURRENT not in selection["providers"],"original four retained native selection differs")
retained={}
for n,e in selection["providers"].items():
    selected_files={}
    for f in e["files"]:
        original=EXTRA_ROOT/"evidence"/(f["git_blob"]+".bin");dest=W/f["relative_path"]
        cp(original,dest,f);selected_files[f["relative_path"]]=rec(dest)
    retained[n]=dict(outcome=selected_files[e["outcome_path"]],registry=selected_files[e["registry_path"]],
        actions=[dict(record=selected_files[x["record_path"]],log=selected_files[x["log_path"]]) for x in e["actions"]],
        audit=e["audit"],files=list(selected_files.values()),original_status="SCOPED_RESEARCH_ACCEPTANCE",accepted_dependency_replays=0)
spec=parsed(W/"input/current_16138/capture_spec.json")
q=parsed(W/"input/current_16138/outcome.json");registry=parsed(W/"input/current_16138/accepted.json")
need(spec["module"]==q["module"]==CURRENT and q["status"]=="SCOPED_RESEARCH_ACCEPTANCE" and q["all_actions"]==4,"current16138 acceptance differs")
need(spec["original_action_count"]==4 and spec["raw_receipts_reconstructed"] is False and tuple(a["name"] for a in q["actions"])==ACTIONS,"actual receipt capture boundary differs")
for kind in ("source","object"):need(normal(q[kind])==normal(P["providers"][CURRENT][kind])==normal(spec[kind]),"current16138 source/object tuple differs")
native_dir=W/"input/retained_native/BSixteenThirteenEightPlusReturn"
current_files=[];capture_rows=[]
for key,filename in (("outcome","outcome.json"),("registry","accepted.json")):
    original=Path(spec[key]["original_path"]);dest=native_dir/filename
    cp(original,dest,spec[key]);current_files.append(rec(dest));capture_rows.append(dict(original=pin(original),captured=rec(dest)))
cp(Path(q["audit"]["path"]),native_dir/"selected_audit.lean",q["audit"]);current_files.append(rec(native_dir/"selected_audit.lean"))
need(parsed(native_dir/"outcome.json")==q and parsed(native_dir/"accepted.json")==registry,"actual native parent files differ from pinned cloud bodies")
actual_actions=[]
outcome_parent=Path(spec["outcome"]["original_path"]).parent
for i,(old,s) in enumerate(zip(q["actions"],spec["actions"])):
    need(s["index"]==i and s["name"]==old["name"]==ACTIONS[i],"original action order differs")
    original_record=Path(s["record_path"]);original_log=Path(s["log_path"])
    need(original_record==outcome_parent/(old["name"]+".json") and original_log==outcome_parent/(old["name"]+".log") and str(original_log)==old["log"],"actual action path differs")
    need(original_record.is_file() and not original_record.is_symlink() and original_log.is_file() and not original_log.is_symlink(),"actual action file missing")
    record_bytes=original_record.read_bytes();log_bytes=original_log.read_bytes()
    need(json.loads(record_bytes)==old,"actual raw JSON does not equal pinned original action")
    need(hashlib.sha256(log_bytes).hexdigest()==s["expected_log_sha256"]==old["log_sha256"],"actual original log digest differs")
    record_dest=native_dir/(old["name"]+".json");log_dest=native_dir/(old["name"]+".log")
    put(record_dest,record_bytes);put(log_dest,log_bytes)
    record=rec(record_dest);log=rec(log_dest);current_files.extend((record,log))
    actual_actions.append(dict(record=record,log=log))
    capture_rows.extend((dict(original=pin(original_record),captured=record),dict(original=pin(original_log),captured=log)))
retained[CURRENT]=dict(outcome=rec(native_dir/"outcome.json"),registry=rec(native_dir/"accepted.json"),audit=q["audit"],
    files=current_files,actions=actual_actions,original_status="SCOPED_RESEARCH_ACCEPTANCE",accepted_dependency_replays=0,
    capture_method="ACTUAL_EXISTING_RAW_BYTES_JSON_EQUALITY_AND_ORIGINAL_LOG_SHA256")
js(W/"input/current_16138/capture.json",dict(schema="p196.fifth-one132.actual-native-evidence-capture.v1",status="EXACT_ORIGINAL_RAW_BYTES_CAPTURED",module=CURRENT,files=capture_rows,raw_json_reconstructed=False,native_actions=0))
source=W/"sources/P196/Direct196Overflow/BFifthOneSixteenThirteenReturn.lean"
audit=W/"audits/BFifthOneSixteenThirteenReturn.full1.audit.lean"
sm=parsed(W/"input/source_packet/path_map.json")
for original,dest in (("source/P196/Direct196Overflow/BFifthOneSixteenThirteenReturn.lean.txt",source),("audit/BFifthOneSixteenThirteenReturn.full1.audit.lean.txt",audit)):
    f=next(x for x in sm["files"] if x["path"]==original);cp(W/"input/source_packet"/original,dest,f)
need(pin(source)["git_blob"]=="ddee00d00796fef6fbf66f62fd5dbf8682c5a330" and pin(audit)["git_blob"]=="e56b9ddda1bdac8036f707e9e1b85097acaedf97","reviewed target source/audit differ")
cp(source,R/rel(NAME,"source"),pin(source));cp(audit,R/audit.relative_to(W),pin(audit))
ns="Direct196Overflow.BFifthOneSixteenThirteenReturn";src=source.read_text();aud=audit.read_text()
imports=re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",src,re.M)
theorems=[ns+"."+x for x in re.findall(r"^theorem (\w+)",src,re.M)]
defs=[ns+"."+x for x in re.findall(r"^def (\w+)",src,re.M)]
qual=lambda x:x if x.startswith("Direct196Overflow.") else ns+"."+x
endpoints=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",aud,re.M)]
inline=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",src,re.M)]
need(endpoints==inline==theorems+defs and len(theorems)==len(defs)==1,"full1/one-predicate endpoint inventory differs")
t=dict(module=NAME,source=pin(source),audit=pin(audit),source_path=str(source.relative_to(W)),audit_path=str(audit.relative_to(W)),imports=imports,endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,credit_classification="NEW_PENDING_THIN_SAME_WITNESS_COMPOSITION",source_author="/root/lean_environment/retained169_scope_check")
graph={n:p["imports"] for n,p in P["providers"].items()};graph[NAME]=imports
need(parsed(W/"input/dependency_graph.json")==graph,"fixed source graph differs")
plan=parsed(W/"input/source_graph_plan.json")
peer=parsed(W/"peers/f1thin/path_map.json")
baseline=dict(schema="p196.retained120.explicit-recovery-authority.v1",selection=dig((W/"input/baseline120.json").read_bytes()),provider_result=rec(W/"input/provider_restoration_result.json"),runtime_report=rec(W/"input/runtime_recovery_report.json"),runtime_manifest=rec(W/"input/runtime_manifest.json"),accepted_proof_rebuilds=0,accepted_proof_replays=0)
historical={}
for n,p in P["providers"].items():
    if n in P120["providers"]:continue
    e=p.get("evidence",{})
    if "gate" in e:historical[n]=rec(W/"input/historical_gates"/(e["gate"]["git_blob"]+".json"))
need(len(historical)==6 and len(retained)==5,"historical/native partition differs")
authority=dict(schema="p196.fifth-one.portable132-authority.v1",baseline120=baseline,scope_copy=rec(R/"restoration.json"),additional_historical_gates=historical,
    extra_recovery_index=rec(W/"input/extra9_restoration_index.json"),portable136=rec(W/"input/portable136.json"),additional7_restoration=rec(W/"input/additional7_restoration_actual.json"),
    current16138_capture=rec(W/"input/current_16138/capture.json"),accepted_proof_rebuilds=0,accepted_proof_replays=0,historical_fourth_gate_imputed=False)
ready=dict(schema="p196.runtime-readiness.explicit-recovery.v2",status="EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION",manifest_sha256=MANIFEST["sha256"],compiler_sha256=P["runtime"]["compiler_sha256"],checker_sha256=P["runtime"]["checker_sha256"],runtime_equivalence_report=baseline["runtime_report"],original_runtime_manifest=OLD["runtime_manifest"],native_actions=0)
js(W/"input/runtime_readiness.json",ready);js(W/"input/selected_targets.json",[t])
C=dict(schema="p196.fifth-one-sixteen-thirteen-portable-native.v1",status="PREPARED_UNEXECUTED",
 runtime=P["runtime"],runtime_manifest=pin(W/"input/runtime_manifest.json"),original_runtime_manifest=OLD["runtime_manifest"],
 runtime_paths=dict(root=str(RT_ROOT),official_root=rt["runtime_root"],compiler=rt["compiler"],checker=rt["checker"]),
 allowed_axioms=P["allowed_axioms"],limits=P["limits"],execution_owner="/root",control_author="/root/lean_environment/retained169_scope_check",
 source_author="/root/lean_environment/retained169_scope_check",source_peer_authors=["/root"],targets=[t],retained_acceptances=retained,accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=133,
 full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=2,
 closure=dict(combined_inventory=pin(W/"input/providers.json"),base140=pin(W/"input/base140.json"),baseline120=pin(W/"input/baseline120.json"),original84=pin(W/"input/original84.json"),providers=132,source_bytes=sum(p["source"]["bytes"] for p in P["providers"].values()),object_bytes=sum(p["object"]["bytes"] for p in P["providers"].values())),
 utility=pin(W/"controls/reference_gate_utility.py"),source_graph_plan=pin(W/"input/source_graph_plan.json"),
 source_packet_maps=[rec(W/"input/source_packet/path_map.json")],
 source_packet_payloads=[rec(W/"input/source_packet"/e["path"]) for e in sm["files"]],
 source_peers=[rec(W/"peers/f1thin/path_map.json")],
 source_peer_payloads=[rec(W/"peers/f1thin"/e["path"]) for e in peer["files"]],
 historical_boundaries=plan["historical_boundaries"],portable_recovery_authority=authority,
 prior_status=parsed(W/"input/status_boundary.json"),
 additional_scope_notes=dict(target_source_audit="BYTE_IDENTICAL_TO_ROOT_INDEPENDENT_PEER",source_peer_native_pending_remark="PRESERVED_HISTORICALLY_LATER_16138_ACCEPTANCE_BOUND_ADDITIVELY",old_predicate_fields_new_math_credit=0,original140_authority="EXACT_RETAINED_TUPLES_NO_ANCESTOR_CONTROLLER_EXECUTION",independent_peer=rec(W/"peers/f1thin/path_map.json"),native_owner="/root"))
C["authority_inputs"]=[rec(p) for p in sorted((W/"input").rglob("*")) if p.is_file()]
js(W/"controls/config.json",C)
cs=pin(W/"controls/config.json")["sha256"]
common=(W/"controls/common.template.py").read_text();need(common.count("__CONFIG_SHA256__")==1,"config placeholder differs")
common=common.replace("__CONFIG_SHA256__",cs);put(W/"controls/common.py",common.encode())
d=parsed(W/"input/control_derivation.json")
d["common_changes"].append(dict(before="__CONFIG_SHA256__",after=cs))
for key,old_path,new_path in (("common_changes","reference/common.original.template.py","controls/common.py"),("portable_authority_changes","reference/portable_authority.original.py","controls/portable_authority.py"),("runner_changes","reference/runner.original.py","controls/run_fifth_one_sixteen_thirteen.py")):
    old=(W/old_path).read_text();forward=old
    for edit in d[key]:
        need(forward.count(edit["before"])==1,"nonunique controller edit "+key);forward=forward.replace(edit["before"],edit["after"],1)
    selected=(W/new_path).read_text();need(forward==selected,"whole controller derivation differs "+key)
    inverse=selected
    for edit in reversed(d[key]):
        need(inverse.count(edit["after"])==1,"nonunique inverse edit "+key);inverse=inverse.replace(edit["after"],edit["before"],1)
    need(inverse==old,"whole inverse differs "+key)
runner=(W/"controls/run_fifth_one_sixteen_thirteen.py").read_text();oldrunner=(W/"reference/runner.original.py").read_text()
block=lambda x:x[x.index("    try:\n     text=action"):x.index("    except BaseException")].encode()
need(block(runner)==block(oldrunner),"literal four gate/acceptance body changed")
need(pin(W/"controls/baseline120_authority.py")["git_blob"]=="34d64bc706fdd15e83ae575e452e30949262e59e" and pin(W/"controls/reference_gate_utility.py")["git_blob"]=="deed45c8ca9bcf6ae7815250c20e8e7b1945c673","literal authority or utility changed")
d.update(original_common=pin(W/"reference/common.original.template.py"),original_runner=pin(W/"reference/runner.original.py"),original_portable_authority=pin(W/"reference/portable_authority.original.py"),selected_common=pin(W/"controls/common.py"),selected_runner=pin(W/"controls/run_fifth_one_sixteen_thirteen.py"),selected_portable_authority=pin(W/"controls/portable_authority.py"),complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,selected_target_source_audit_unchanged=True,source_peer_rerun=False,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
js(W/"controls/control_delta.json",d)
print(json.dumps(dict(status="PREPARED_UNEXECUTED",providers=132,graph=133,full_theorems=1,predicates=1,endpoints=2,config=pin(W/"controls/config.json"),runner=pin(W/"controls/run_fifth_one_sixteen_thirteen.py"),native_actions=0,accepted_rebuilds=0,accepted_replays=0),indent=2))
