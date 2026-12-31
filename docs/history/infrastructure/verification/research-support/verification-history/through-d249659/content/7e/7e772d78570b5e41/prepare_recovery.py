#!/usr/bin/env python3
"""Prepare measured16138 namespace retry from accepted bytes; never invoke native tools."""
from pathlib import Path
import hashlib,json,os,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
R=W/"stage"
NAME="P196.Direct196Overflow.BSixteenThirteenEightPlusReturn"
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
def put(p,b):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(p.read_bytes()==b,"preparation collision: "+str(p))
    else:p.write_bytes(b)
def js(p,o):put(p,(json.dumps(o,indent=2)+"\n").encode())
def cp(p,q,expected):
    p=Path(p);q=Path(q);data=p.read_bytes();exact(data,expected)
    q.parent.mkdir(parents=True,exist_ok=True)
    if q.exists():need(q.read_bytes()==data,"copy collision: "+str(q))
    else:
        try:os.link(p,q)
        except OSError:q.write_bytes(data)
    need(q.is_file() and not q.is_symlink(),"selected file is not regular")
    exact(q.read_bytes(),expected)
def rel(n,k):return ("sources/" if k=="source" else "lib/")+n.replace(".","/")+(".lean" if k=="source" else ".olean")
need(not (W/"controls/manifest.json").exists() and not (R/"attempts").exists() and not (R/"accepted.json").exists(),"new scope is already sealed or invoked")
for e in json.loads((W/"capsule_inputs.json").read_bytes())["files"]:exact((W/e["relative_path"]).read_bytes(),e)
P=json.loads((W/"input/providers.json").read_bytes())
P0=json.loads((W/"input/base140.json").read_bytes())
P120=json.loads((W/"input/baseline120.json").read_bytes())
OLD=json.loads((W/"input/original84.json").read_bytes())
need(len(P["providers"])==129 and all(p==P0["providers"][n] for n,p in P["providers"].items()),"fixed129 retained tuples differ")
cp(BASE_ROOT/"restoration_result_001.json",W/"input/provider_restoration_result.json",REPORT)
cp(RT_ROOT/"runtime_recovery_receipt.json",W/"input/runtime_recovery_report.json",RUNTIME)
cp(RT_ROOT/"official/runtime_manifest.json",W/"input/runtime_manifest.json",MANIFEST)
rt=json.loads((W/"input/runtime_recovery_report.json").read_bytes())
restored=[]
for n,p in P["providers"].items():
    origin_root=BASE_ROOT if n in P120["providers"] else EXTRA_ROOT/"stage"
    row=dict(module=n,local={})
    for kind in ("source","object"):
        origin=origin_root/rel(n,kind);dest=R/rel(n,kind);cp(origin,dest,p[kind])
        row["local"][kind]=dict(origin=pin(origin),selected=pin(dest))
    need(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",(R/rel(n,"source")).read_text(),re.M)==p["imports"],"provider import differs")
    restored.append(row)
js(R/"restoration.json",dict(schema="p196.16138.scope-copy.v1",status="EXACT_ACCEPTED_BYTES_NO_NATIVE",provider_count=129,records=restored,accepted_rebuilds=0,accepted_replays=0))
selection=json.loads((W/"input/retained_native_manifest.json").read_bytes())
retained={}
for n,e in selection["providers"].items():
    selected_files={}
    for f in e["files"]:
        origin=EXTRA_ROOT/"evidence"/(f["git_blob"]+".bin")
        dest=W/f["relative_path"];cp(origin,dest,f)
        selected_files[f["relative_path"]]=rec(dest)
    retained[n]=dict(outcome=selected_files[e["outcome_path"]],registry=selected_files[e["registry_path"]],
        actions=[dict(record=selected_files[x["record_path"]],log=selected_files[x["log_path"]]) for x in e["actions"]],
        audit=e["audit"],files=list(selected_files.values()),original_status="SCOPED_RESEARCH_ACCEPTANCE",accepted_dependency_replays=0)
source=W/"sources/P196/Direct196Overflow/BSixteenThirteenEightPlusReturn.lean"
audit=W/"audits/BSixteenThirteenEightPlusReturn.full2.audit.lean"
sm=json.loads((W/"input/source_packet/path_map.json").read_bytes())
rm=json.loads((W/"input/namespace_repair/path_map.json").read_bytes())
for origin,dest in (("source/P196/Direct196Overflow/BSixteenThirteenEightPlusReturn.lean",source),("audit/BSixteenThirteenEightPlusReturn.full2.audit.lean",audit)):
    q=next(x for x in rm["files"] if x["path"]==origin);cp(W/"input/namespace_repair"/origin,dest,q)
need(pin(source)["git_blob"]=="aca341e610bb80728d99efbd8fda527e30c269a1" and pin(audit)["git_blob"]=="2fab21162777f2ce479e0a114eaff454d6524d08","selected namespace repair differs")
cp(source,R/rel(NAME,"source"),pin(source));cp(audit,R/audit.relative_to(W),pin(audit))
ns="Direct196Overflow.BSixteenThirteenEightPlusReturn";src=source.read_text();aud=audit.read_text()
imports=re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",src,re.M)
theorems=[ns+"."+x for x in re.findall(r"^theorem (\w+)",src,re.M)]
defs=[ns+"."+x for x in re.findall(r"^def (\w+)",src,re.M)]
qual=lambda x:x if x.startswith("Direct196Overflow.") else ns+"."+x
endpoints=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",aud,re.M)]
inline=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",src,re.M)]
need(endpoints==inline==theorems+defs and len(theorems)==len(defs)==2,"full2/two-predicate endpoint inventory changed")
t=dict(module=NAME,source=pin(source),audit=pin(audit),source_path=str(source.relative_to(W)),audit_path=str(audit.relative_to(W)),imports=imports,endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,credit_classification="NEW_PENDING_SOURCE_NAMESPACE_RETRY_WITH_FAILED_ACTION_PRESERVED",source_author="/root/lean_environment")
graph={n:p["imports"] for n,p in P["providers"].items()};graph[NAME]=imports
need(json.loads((W/"input/dependency_graph.json").read_bytes())==graph,"fixed source graph differs")
plan=json.loads((W/"input/source_graph_plan.json").read_bytes())
peer=json.loads((W/"peers/16138/path_map.json").read_bytes())
dpeer=json.loads((W/"peers/namespace_delta/path_map.json").read_bytes())
baseline=dict(schema="p196.retained120.explicit-recovery-authority.v1",selection=dig((W/"input/baseline120.json").read_bytes()),provider_result=rec(W/"input/provider_restoration_result.json"),runtime_report=rec(W/"input/runtime_recovery_report.json"),runtime_manifest=rec(W/"input/runtime_manifest.json"),accepted_proof_rebuilds=0,accepted_proof_replays=0)
historical={}
for n in P["providers"]:
    if n in P120["providers"]:continue
    e=P["providers"][n].get("evidence",{})
    if "gate" in e:historical[n]=rec(W/"input/historical_gates"/(e["gate"]["git_blob"]+".json"))
authority=dict(schema="p196.16138.portable129-authority.v1",baseline120=baseline,scope_copy=rec(R/"restoration.json"),additional_historical_gates=historical,extra_recovery_index=rec(W/"input/extra9_restoration_index.json"),accepted_proof_rebuilds=0,accepted_proof_replays=0,historical_fourth_gate_imputed=False)
ready=dict(schema="p196.runtime-readiness.explicit-recovery.v2",status="EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION",manifest_sha256=MANIFEST["sha256"],compiler_sha256=P["runtime"]["compiler_sha256"],checker_sha256=P["runtime"]["checker_sha256"],runtime_equivalence_report=baseline["runtime_report"],original_runtime_manifest=OLD["runtime_manifest"],native_actions=0)
js(W/"input/runtime_readiness.json",ready)
js(W/"input/selected_targets.json",[t])
C=dict(schema="p196.sixteen-thirteen-eight-plus-namespace-retry.v3",status="PREPARED_UNEXECUTED",
 runtime=P["runtime"],runtime_manifest=pin(W/"input/runtime_manifest.json"),original_runtime_manifest=OLD["runtime_manifest"],
 runtime_paths=dict(root=str(RT_ROOT),official_root=rt["runtime_root"],compiler=rt["compiler"],checker=rt["checker"]),
 allowed_axioms=P["allowed_axioms"],limits=P["limits"],execution_owner="/root",control_author="/root/lean_environment",
 source_author="/root/lean_environment",source_peer_authors=["/root/lean_environment/retained169_scope_check"],
 targets=[t],retained_acceptances=retained,accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=130,
 full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,
 closure=dict(combined_inventory=pin(W/"input/providers.json"),base140=pin(W/"input/base140.json"),baseline120=pin(W/"input/baseline120.json"),original84=pin(W/"input/original84.json"),providers=129,source_bytes=sum(p["source"]["bytes"] for p in P["providers"].values()),object_bytes=sum(p["object"]["bytes"] for p in P["providers"].values())),
 utility=pin(W/"controls/reference_gate_utility.py"),source_graph_plan=pin(W/"input/source_graph_plan.json"),
 source_packet_maps=[rec(W/"input/source_packet/path_map.json"),rec(W/"input/namespace_repair/path_map.json")],
 source_packet_payloads=[rec(W/"input/source_packet"/e["path"]) for e in sm["files"]]+[rec(W/"input/namespace_repair"/e["path"]) for e in rm["files"]],
 source_peers=[rec(W/"peers/16138/path_map.json"),rec(W/"peers/namespace_delta/path_map.json")],
 source_peer_payloads=[rec(W/"peers/16138"/e["name"]) for e in peer["payloads"]]+[rec(W/e["relative_path"]) for e in json.loads((W/"input/namespace_delta_selection.json").read_bytes())["files"]],
 historical_boundaries=plan["historical_boundaries"],portable_recovery_authority=authority,
 prior_interruption=json.loads((W/"input/prior_status.json").read_bytes()),
 additional_scope_notes=dict(source_audit="EXACT_TWO_NAMESPACE_OPENER_REPAIR",accepted_supplier_new_math_credit=0,original140_authority="EXACT_RETAINED_TUPLES_AND_RECEIPTS_NO_ANCESTOR_CONTROLLER_EXECUTION",independent_peer=rec(W/"peers/16138/path_map.json"),no_actual69_dependency=True))
C["authority_inputs"]=[rec(p) for p in sorted((W/"input").glob("*.json"))]
js(W/"controls/config.json",C)
cs=pin(W/"controls/config.json")["sha256"]
common=(W/"controls/common.template.py").read_text();need(common.count("__CONFIG_SHA256__")==1,"config placeholder differs")
common=common.replace("__CONFIG_SHA256__",cs);put(W/"controls/common.py",common.encode())
d=json.loads((W/"input/control_derivation.json").read_bytes())
d["common_changes"].append(dict(before="__CONFIG_SHA256__",after=cs))
oldcommon=(W/"reference/common.original.template.py").read_text()
forward=oldcommon
for edit in d["common_changes"]:
    need(forward.count(edit["before"])==1,"common edit nonunique");forward=forward.replace(edit["before"],edit["after"],1)
need(forward==common,"complete common inverse differs")
runner=(W/"controls/run_sixteen_thirteen_eight_plus.py").read_text();inverse=runner
for edit in reversed(d["runner_changes"]):
    need(inverse.count(edit["after"])==1,"runner edit nonunique");inverse=inverse.replace(edit["after"],edit["before"],1)
oldrunner=(W/"reference/runner.original.py").read_text()
need(inverse==oldrunner,"complete runner inverse differs")
base=(W/"reference/baseline_authority.original.py").read_text()
for edit in d["baseline_authority_changes"]:
    need(base.count(edit["before"])==1,"baseline authority edit nonunique");base=base.replace(edit["before"],edit["after"],1)
need(base==(W/"controls/baseline120_authority.py").read_text(),"whole baseline authority derivation differs")
block=lambda x:x[x.index("    try:\n     text=action"):x.index("    except BaseException")].encode()
need(block(runner)==block(oldrunner),"four original gate bodies changed")
d.update(original_common=pin(W/"reference/common.original.template.py"),original_runner=pin(W/"reference/runner.original.py"),selected_common=pin(W/"controls/common.py"),selected_runner=pin(W/"controls/run_sixteen_thirteen_eight_plus.py"),complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,original_source_audit_unchanged=False,all_other_source_audit_bytes_unchanged=True,namespace_repair_map=rec(W/"input/namespace_repair/path_map.json"),accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
js(W/"controls/control_delta.json",d)
print(json.dumps(dict(status="PREPARED_UNEXECUTED",providers=129,graph=130,full_theorems=2,predicates=2,endpoints=4,new_actions=4,config=pin(W/"controls/config.json"),runner=pin(W/"controls/run_sixteen_thirteen_eight_plus.py"),native_actions=0,accepted_rebuilds=0,accepted_replays=0),indent=2))
