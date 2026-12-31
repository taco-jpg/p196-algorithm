#!/usr/bin/env python3
"""Prepare the separate1670 alpha retry from exact historical bytes; no proof execution."""
from pathlib import Path
import hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
EXPECTED_ROOT=Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-sixteen-seven-unused-native-retry-v2")
R=W/"stage"
NAME="P196.Direct196Overflow.BSixteenSevenZero"
STANDARD=("Lean","Std")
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
need(len(P["providers"])==125 and set(P["providers"])<=set(P0["providers"]),"fixed125 selection differs")
need(all(p==P0["providers"][n] for n,p in P["providers"].items()),"whole125 provider records differ")
need(P["topological_order"]==parsed(W/"input/repair_packet/dependency_plan.json")["topological_order"],"selected author provider order differs")
need(set(origins)==set(P["providers"]),"actual origin selection differs")
cp(BASE_ROOT/"restoration_result_001.json",W/"input/provider_restoration_result.json",REPORT)
cp(RT_ROOT/"runtime_recovery_receipt.json",W/"input/runtime_recovery_report.json",RUNTIME)
cp(RT_ROOT/"official/runtime_manifest.json",W/"input/runtime_manifest.json",MANIFEST)
rt=parsed(W/"input/runtime_recovery_report.json")
restored=[]
for n in P["topological_order"]:
    p=P["providers"][n];origin=origins[n]
    need(origin["imports"]==p["imports"],"origin imports differ")
    need(n in PORT["providers"] and PORT["providers"][n]["imports"]==p["imports"],"portable136 member differs")
    for k in ("source","object"):need(normal(PORT["providers"][n][k])==normal(origin[k])==normal(p[k]),"portable tuple differs")
    row=dict(module=n,local={})
    for kind in ("source","object"):
        need(normal(origin[kind])==normal(p[kind]),"selected origin tuple differs")
        original=Path(origin[kind]["path"]);dest=R/rel(n,kind);cp(original,dest,p[kind])
        row["local"][kind]=dict(origin=pin(original),selected=pin(dest))
    need(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",(R/rel(n,"source")).read_text(),re.M)==p["imports"],"whole provider source imports differ")
    restored.append(row)
js(R/"restoration.json",dict(schema="p196.sixteen-seven125.scope-copy.v1",status="EXACT_ACCEPTED_BYTES_NO_NATIVE",provider_count=125,records=restored,accepted_rebuilds=0,accepted_replays=0))
retained={} # This exact125 closure has no scoped native supplier.
source=W/"sources/P196/Direct196Overflow/BSixteenSevenZero.lean"
audit=W/"audits/BSixteenSevenZero.full5.audit.lean"
sm=parsed(W/"input/repair_packet/path_map.json")
om=parsed(W/"input/original_packet/path_map.json")
repair_selection=parsed(W/"input/repair_selection.json")
cp(W/repair_selection["selected_source"]["relative_path"],source,repair_selection["selected_source"])
cp(W/repair_selection["unchanged_audit"]["relative_path"],audit,repair_selection["unchanged_audit"])
need(pin(source)["git_blob"]=="89ee7618ce8840dc9a64ccec50ec635523bb9cb6" and pin(audit)["git_blob"]=="d8722036e6cea6e508fce7ae2ec5d3b83bd8f4ad","selected alpha source/full5 audit differ")
cp(source,R/rel(NAME,"source"),pin(source));cp(audit,R/audit.relative_to(W),pin(audit))
ns="Direct196Overflow.BSixteenSevenZero";src=source.read_text();aud=audit.read_text()
imports=re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",src,re.M)
theorems=[ns+"."+x for x in re.findall(r"^theorem (\w+)",src,re.M)]
defs=[ns+"."+x for x in re.findall(r"^def (\w+)",src,re.M)]
qual=lambda x:x if x.startswith("Direct196Overflow.") else ns+"."+x
endpoints=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",aud,re.M)]
inline=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",src,re.M)]
need(endpoints==inline==theorems+defs and len(theorems)==5 and len(defs)==0,"full5/no-predicate endpoint inventory differs")
t=dict(module=NAME,source=pin(source),audit=pin(audit),source_path=str(source.relative_to(W)),audit_path=str(audit.relative_to(W)),imports=imports,endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,credit_classification="NEW_PENDING_SOURCE_PRIVATE_NAME_REFERENCE_AND_ONE_BYTE_ALPHA_REPAIR",source_author="/root/issue_frontier")
graph={n:p["imports"] for n,p in P["providers"].items()};graph[NAME]=imports
need(parsed(W/"input/dependency_graph.json")==graph,"fixed source graph differs")
plan=parsed(W/"input/source_graph_plan.json")
peer=parsed(W/"peers/1670/path_map.json")
baseline=dict(schema="p196.retained120.explicit-recovery-authority.v1",selection=dig((W/"input/baseline120.json").read_bytes()),provider_result=rec(W/"input/provider_restoration_result.json"),runtime_report=rec(W/"input/runtime_recovery_report.json"),runtime_manifest=rec(W/"input/runtime_manifest.json"),accepted_proof_rebuilds=0,accepted_proof_replays=0)
historical={}
for n,p in P["providers"].items():
    if n in P120["providers"]:continue
    e=p.get("evidence",{})
    if "gate" in e:historical[n]=rec(W/"input/historical_gates"/(e["gate"]["git_blob"]+".json"))
need(len(historical)==5 and retained=={},"historical125/no-scoped-native partition differs")
authority=dict(schema="p196.sixteen-seven.portable125-authority.v1",baseline120=baseline,scope_copy=rec(R/"restoration.json"),additional_historical_gates=historical,
    extra_recovery_index=rec(W/"input/extra9_restoration_index.json"),portable136=rec(W/"input/portable136.json"),priority9_restoration=rec(W/"input/priority9_restoration_actual.json"),accepted_proof_rebuilds=0,accepted_proof_replays=0,historical_fourth_gate_imputed=False)
ready=dict(schema="p196.runtime-readiness.explicit-recovery.v2",status="EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION",manifest_sha256=MANIFEST["sha256"],compiler_sha256=P["runtime"]["compiler_sha256"],checker_sha256=P["runtime"]["checker_sha256"],runtime_equivalence_report=baseline["runtime_report"],original_runtime_manifest=OLD["runtime_manifest"],native_actions=0)
js(W/"input/runtime_readiness.json",ready);js(W/"input/selected_targets.json",[t])
C=dict(schema="p196.sixteen-seven-zero-portable-native.v2",status="PREPARED_UNEXECUTED",
 runtime=P["runtime"],runtime_manifest=pin(W/"input/runtime_manifest.json"),original_runtime_manifest=OLD["runtime_manifest"],
 runtime_paths=dict(root=str(RT_ROOT),official_root=rt["runtime_root"],compiler=rt["compiler"],checker=rt["checker"]),
 allowed_axioms=P["allowed_axioms"],limits=P["limits"],execution_owner="/root",control_author="/root/lean_environment",
 source_author="/root/issue_frontier",source_peer_authors=["/root"],targets=[t],retained_acceptances=retained,accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=126,standard_runtime_roots=list(STANDARD),
 full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,
 closure=dict(combined_inventory=pin(W/"input/providers.json"),base140=pin(W/"input/base140.json"),baseline120=pin(W/"input/baseline120.json"),original84=pin(W/"input/original84.json"),providers=125,source_bytes=sum(p["source"]["bytes"] for p in P["providers"].values()),object_bytes=sum(p["object"]["bytes"] for p in P["providers"].values())),
 utility=pin(W/"controls/reference_gate_utility.py"),source_graph_plan=pin(W/"input/source_graph_plan.json"),
 source_packet_maps=[rec(W/"input/original_packet/path_map.json"),rec(W/"input/repair_packet/path_map.json")],
 source_packet_payloads=[rec(W/"input/original_packet"/e["path"]) for e in om["files"]]+[rec(W/"input/repair_packet"/e["path"]) for e in sm["files"]],
 source_peers=[rec(W/"peers/1670/path_map.json")],
 source_peer_payloads=[rec(W/"peers/1670"/e["path"]) for e in peer["files"]],
 historical_boundaries=plan["historical_boundaries"],portable_recovery_authority=authority,
 prior_status=parsed(W/"input/status_boundary.json"),
 additional_scope_notes=dict(target_source_audit="EXACT_ONE_BYTE_PRIVATE_ALPHA_SOURCE_DELTA_AUDIT_LITERAL",source_peer_native_pending_remark="PRESERVED_UNCHANGED_NO_NATIVE_ACCEPTANCE_CLAIMED",accepted_private_helpers_new_math_credit=0,original140_authority="EXACT_RETAINED_TUPLES_NO_ANCESTOR_CONTROLLER_EXECUTION",independent_peer=rec(W/"peers/1670/path_map.json"),native_owner="/root"))
C["private_alpha_retry"]=repair_selection
C["original_control_author"]="/root/lean_environment/retained169_scope_check"
C["delta_peer_authors"]=["/root/lean_environment/retained169_scope_check"]
C["source_peers"].append(rec(W/"peers/private_alpha/path_map.json"))
C["source_peer_payloads"].extend(rec(W/"peers/private_alpha"/e["path"]) for e in parsed(W/"peers/private_alpha/path_map.json")["payloads"])
C["authority_inputs"]=[rec(p) for p in sorted((W/"input").rglob("*")) if p.is_file()]
js(W/"controls/config.json",C)
cs=pin(W/"controls/config.json")["sha256"]
common=(W/"controls/common.template.py").read_text();need(common.count("__CONFIG_SHA256__")==1,"config placeholder differs")
common=common.replace("__CONFIG_SHA256__",cs);put(W/"controls/common.py",common.encode())
d=parsed(W/"input/control_derivation.json")
d["common_changes"].append(dict(before="__CONFIG_SHA256__",after=cs))
for key,old_path,new_path in (("common_changes","reference/common.original.template.py","controls/common.py"),("portable_authority_changes","reference/portable_authority.original.py","controls/portable_authority.py"),("runner_changes","reference/runner.original.py","controls/run_sixteen_seven_zero.py")):
    old=(W/old_path).read_text();forward=old
    for edit in d[key]:
        need(forward.count(edit["before"])==1,"nonunique controller edit "+key);forward=forward.replace(edit["before"],edit["after"],1)
    selected=(W/new_path).read_text();need(forward==selected,"whole controller derivation differs "+key)
    inverse=selected
    for edit in reversed(d[key]):
        need(inverse.count(edit["after"])==1,"nonunique inverse edit "+key);inverse=inverse.replace(edit["after"],edit["before"],1)
    need(inverse==old,"whole inverse differs "+key)
runner=(W/"controls/run_sixteen_seven_zero.py").read_text();oldrunner=(W/"reference/runner.original.py").read_text()
block=lambda x:x[x.index("    try:\n     text=action"):x.index("    except BaseException")].encode()
need(block(runner)==block(oldrunner),"literal four gate/acceptance body changed")
need(pin(W/"controls/baseline120_authority.py")["git_blob"]=="34d64bc706fdd15e83ae575e452e30949262e59e" and pin(W/"controls/reference_gate_utility.py")["git_blob"]=="deed45c8ca9bcf6ae7815250c20e8e7b1945c673","literal authority or utility changed")
d.update(original_common=pin(W/"reference/common.original.template.py"),original_runner=pin(W/"reference/runner.original.py"),original_portable_authority=pin(W/"reference/portable_authority.original.py"),selected_common=pin(W/"controls/common.py"),selected_runner=pin(W/"controls/run_sixteen_seven_zero.py"),selected_portable_authority=pin(W/"controls/portable_authority.py"),complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,selected_target_source_audit_unchanged=False,complete_audit_unchanged=True,complete_public_source_suffix_unchanged=True,private_alpha_retry=repair_selection,source_peer_rerun=False,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
js(W/"controls/control_delta.json",d)
print(json.dumps(dict(status="PREPARED_UNEXECUTED",providers=125,graph=126,full_theorems=5,predicates=0,endpoints=5,config=pin(W/"controls/config.json"),runner=pin(W/"controls/run_sixteen_seven_zero.py"),native_actions=0,accepted_rebuilds=0,accepted_replays=0),indent=2))
