#!/usr/bin/env python3
"""Prepare the reviewed1518 singleton from exact existing accepted bytes; no native calls."""
from pathlib import Path
import hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
EXPECTED_ROOT=Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-fifteen-eight-family-native-recovery-v1")
R=W/"stage"
NAME="P196.Direct196Overflow.BFifteenEightFamilyReturn"
RT_ROOT=Path("/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc")
ALLOWED_STORES=(
    Path("/workspace/library-files/p196-root94-provider-recovery-5c8c105226cc/stage"),
    Path("/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc/stage"))
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def dig(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def normal(p):return dict(bytes=p["bytes"],sha256=p["sha256"],git_blob=p.get("git_blob",p.get("blob")))
def exact(b,p):need(dig(b)==normal(p),"complete byte identity differs")
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def rec(p):return dict(relative_path=str(Path(p).relative_to(W)),**dig(Path(p).read_bytes()))
def regular(p):
    p=Path(p)
    need(p.is_file() and not p.is_symlink() and not any(q.is_symlink() for q in p.parents),"input is not a regular path: "+str(p))
def put(p,b):
    p=Path(p);need(not p.is_symlink() and not any(q.is_symlink() for q in p.parents),"symbolic output path")
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(p.is_file() and p.read_bytes()==b,"preparation collision: "+str(p))
    else:p.write_bytes(b)
def js(p,o):put(p,(json.dumps(o,indent=2)+"\n").encode())
def cp(origin,dest,expected):
    origin=Path(origin);regular(origin);b=origin.read_bytes();exact(b,expected)
    put(dest,b);regular(dest);exact(Path(dest).read_bytes(),expected)
def rel(n,k):return ("sources/" if k=="source" else "lib/")+n.replace(".","/")+(".lean" if k=="source" else ".olean")
need(W==EXPECTED_ROOT and not W.is_symlink(),"fixed private control root differs")
need(not (W/"controls/manifest.json").exists() and not (R/"attempts").exists() and not (R/"accepted.json").exists(),"scope already sealed or invoked")
capsule=json.loads((W/"capsule_inputs.json").read_bytes())
for p in capsule["files"]:
    q=W/p["relative_path"];regular(q);exact(q.read_bytes(),p)
P=json.loads((W/"input/providers.json").read_bytes())
P0=json.loads((W/"input/base140.json").read_bytes())
OLD=json.loads((W/"input/original84.json").read_bytes())
PORT=json.loads((W/"input/portable136.json").read_bytes())
need(len(P["providers"])==97 and all(p==P0["providers"][n] for n,p in P["providers"].items()),"fixed97 original records differ")
need(set(OLD["providers"])<=set(P["providers"]) and all(p==P["providers"][n] for n,p in OLD["providers"].items()),"original84 records differ")
need(P["runtime"]==P0["runtime"]==OLD["runtime"] and P["limits"]==OLD["limits"],"runtime or resource policy differs")
restored=[]
for n in P["topological_order"]:
    p=P["providers"][n];loc=PORT["providers"][n]
    need(loc["imports"]==p["imports"],"portable import tuple differs")
    row=dict(module=n,imports=p["imports"],original_provider_key=n,local={})
    for kind in ("source","object"):
        need(normal(loc[kind])==normal(p[kind]),"portable source/object pin differs")
        origin=Path(loc[kind]["path"])
        need(any(origin==root/rel(n,kind) for root in ALLOWED_STORES),"unexpected existing provider location")
        dest=R/rel(n,kind);cp(origin,dest,p[kind])
        row["local"][kind]=dict(origin=pin(origin),selected=pin(dest))
    need(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",(R/rel(n,"source")).read_text(),re.M)==p["imports"],"actual provider source imports differ")
    restored.append(row)
js(R/"restoration.json",dict(schema="p196.1518.scope-copy.v1",status="EXACT_ACCEPTED_BYTES_NO_NATIVE",provider_count=97,records=restored,accepted_rebuilds=0,accepted_replays=0,original_authority=rec(W/"input/base140.json"),portable_location_authority=rec(W/"input/portable136.json")))
sm=json.loads((W/"input/source_packet/path_map.json").read_bytes())
source=W/"sources/P196/Direct196Overflow/BFifteenEightFamilyReturn.lean"
audit=W/"audits/BFifteenEightFamilyReturn.full4.audit.lean"
for origin,dest in (("source/P196/Direct196Overflow/BFifteenEightFamilyReturn.lean",source),("audit/BFifteenEightFamilyReturn.full4.audit.lean",audit)):
    p=next(x for x in sm["payloads"] if x["path"]==origin)
    cp(W/"input/source_packet"/origin,dest,p)
need(pin(source)["git_blob"]=="250b3e57bc7818ee9cf608e6399bf05398754574" and pin(audit)["git_blob"]=="fbf1bfabb0a7d2e0379c68adf437ac180017c51a","reviewed target bodies differ")
need(not (R/rel(NAME,"object")).exists(),"target object already exists")
cp(source,R/rel(NAME,"source"),pin(source));cp(audit,R/audit.relative_to(W),pin(audit))
(R/rel(NAME,"object")).parent.mkdir(parents=True,exist_ok=True)
ns="Direct196Overflow.BFifteenEightFamilyReturn";src=source.read_text();aud=audit.read_text()
imports=re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",src,re.M)
theorems=[ns+"."+x for x in re.findall(r"^theorem (\w+)",src,re.M)]
defs=[ns+"."+x for x in re.findall(r"^def (\w+)",src,re.M)]
qual=lambda x:x if x.startswith("Direct196Overflow.") else ns+"."+x
endpoints=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",aud,re.M)]
inline=[qual(x) for x in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",src,re.M)]
need(endpoints==inline==theorems+defs and len(theorems)==4 and len(defs)==2,"reviewed full4/two-predicate inventory differs")
need(imports==["P196.Actual196FourteenSourceNineReturnSlice03","P196.Agent107FoldedTransducer.Agent107TransducerDefs"],"selected runtime imports differ")
t=dict(module=NAME,source=pin(source),audit=pin(audit),source_path=str(source.relative_to(W)),audit_path=str(audit.relative_to(W)),imports=imports,endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,credit_classification="NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE",source_author="/root/issue_frontier")
graph={n:p["imports"] for n,p in P["providers"].items()};graph[NAME]=imports
need(json.loads((W/"input/dependency_graph.json").read_bytes())==graph,"fixed source graph differs")
plan=json.loads((W/"input/source_graph_plan.json").read_bytes())
rt=json.loads((W/"input/runtime_recovery_report.json").read_bytes())
need(rt["status"]=="PASS" and rt["runtime_root"]==str(RT_ROOT/"official/lean-4.19.0-linux"),"actual runtime receipt differs")
compiler=Path(rt["compiler"]);checker=Path(rt["checker"])
regular(compiler);regular(checker)
need(pin(compiler)["sha256"]==P["runtime"]["compiler_sha256"] and pin(checker)["sha256"]==P["runtime"]["checker_sha256"],"current runtime binaries differ")
authority=dict(schema="p196.61414.exact97-restored-authority.v1",
 provider_result=rec(W/"input/provider_restoration_result.json"),
 priority9_result=rec(W/"input/priority9_restoration_actual.json"),
 portable136=rec(W/"input/portable136.json"),
 runtime_report=rec(W/"input/runtime_recovery_report.json"),
 runtime_manifest=rec(W/"input/runtime_manifest.json"),
 scope_copy=rec(R/"restoration.json"),
 accepted_proof_rebuilds=0,accepted_proof_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)
ready=dict(schema="p196.runtime-readiness.explicit-recovery.v2",status="EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION",
 manifest_sha256=authority["runtime_manifest"]["sha256"],compiler_sha256=P["runtime"]["compiler_sha256"],checker_sha256=P["runtime"]["checker_sha256"],
 runtime_equivalence_report=authority["runtime_report"],original_runtime_manifest=OLD["runtime_manifest"],native_actions=0,
 basis="Pinned complete prior official-runtime recovery report; current compiler/checker bytes verified. No runtime rebuild or tool execution.")
js(W/"input/runtime_readiness.json",ready)
js(W/"input/selected_targets.json",[t])
C=dict(schema="p196.fifteen-eight-family-portable-contract.v1",status="PREPARED_UNEXECUTED",
 runtime=P["runtime"],runtime_manifest=pin(W/"input/runtime_manifest.json"),original_runtime_manifest=OLD["runtime_manifest"],
 runtime_paths=dict(root=str(RT_ROOT),official_root=rt["runtime_root"],compiler=rt["compiler"],checker=rt["checker"]),
 allowed_axioms=P["allowed_axioms"],limits=P["limits"],execution_owner="/root",
 control_author="/root/lean_environment",source_author="/root/issue_frontier",source_peer_authors=["/root/lean_environment/retained169_scope_check"],
 targets=[t],retained_acceptances={},accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=98,
 full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,
 closure=dict(combined_inventory=pin(W/"input/providers.json"),base140=pin(W/"input/base140.json"),original84=pin(W/"input/original84.json"),portable136=pin(W/"input/portable136.json"),providers=97,source_bytes=sum(p["source"]["bytes"] for p in P["providers"].values()),object_bytes=sum(p["object"]["bytes"] for p in P["providers"].values())),
 utility=pin(W/"controls/reference_gate_utility.py"),source_graph_plan=pin(W/"input/source_graph_plan.json"),
 source_packet_maps=[rec(W/"input/source_packet/path_map.json")],
 source_packet_payloads=[rec(W/"input/source_packet"/e["path"]) for e in sm["payloads"]],
 source_peers=[rec(W/"peers/1518/path_map.json")],
 source_peer_payloads=[rec(W/"peers/1518"/e["name"]) for e in json.loads((W/"peers/1518/path_map.json").read_bytes())["payloads"]],
 historical_boundaries=plan["historical_boundaries"],portable_recovery_authority=authority,
 additional_scope_notes=dict(source_audit="EXACT_REVIEWED_BODIES_UNCHANGED",accepted_supplier_new_math_credit=0,original140_authority="LITERAL_RECORD_SUBSET_WITH_CURRENT_EXACT_BYTES",independent_peer=rec(W/"peers/1518/path_map.json"),target_native_status="UNINVOKED",copied_D_helpers="SOURCE_ATTRIBUTION_ONLY_NOT_A_RUNTIME_IMPORT",copied_61414_helper="LITERAL_ZERO_CREDIT_SOURCE_DONOR_NOT_A_RUNTIME_IMPORT"))
C["authority_inputs"]=[rec(p) for p in sorted((W/"input").glob("*.json"))]
js(W/"controls/config.json",C)
config_sha=pin(W/"controls/config.json")["sha256"]
common=(W/"controls/common.template.py").read_text()
need(common.count("__CONFIG_SHA256__")==1,"config placeholder differs")
common=common.replace("__CONFIG_SHA256__",config_sha)
put(W/"controls/common.py",common.encode())
d=json.loads((W/"input/control_derivation.json").read_bytes())
d["common_changes"].append(dict(before="__CONFIG_SHA256__",after=config_sha))
original=(W/"reference/common.original.template.py").read_text()
for edit in d["common_changes"]:
    need(original.count(edit["before"])==1,"common edit nonunique")
    original=original.replace(edit["before"],edit["after"],1)
need(original==common,"whole common forward derivation differs")
runner=(W/"controls/run_fifteen_eight_family.py").read_text()
inverse=runner
for edit in reversed(d["runner_changes"]):
    need(inverse.count(edit["after"])==1,"runner inverse edit nonunique")
    inverse=inverse.replace(edit["after"],edit["before"],1)
oldrunner=(W/"reference/runner.original.py").read_text()
need(inverse==oldrunner,"whole runner inverse differs")
block=lambda text:text[text.index("    try:\n     text=action"):text.index("    except BaseException")].encode()
need(block(runner)==block(oldrunner),"literal four-gate block changed")
oldruntime=(W/"reference/baseline_authority.original.py").read_text()
oldruntime=oldruntime[oldruntime.index("    runtime=json.loads"):]
need((W/"controls/subset_authority.py").read_text().endswith(oldruntime),"original runtime authority block changed")
d.update(original_common=pin(W/"reference/common.original.template.py"),original_runner=pin(W/"reference/runner.original.py"),
 selected_common=pin(W/"controls/common.py"),selected_runner=pin(W/"controls/run_fifteen_eight_family.py"),
 complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,
 runtime_authority_block=dig(oldruntime.encode()),runtime_authority_block_unchanged=True,
 original_source_audit_unchanged=True,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
js(W/"controls/control_delta.json",d)
print(json.dumps(dict(status="PREPARED_UNEXECUTED",providers=97,graph=98,full_theorems=4,predicates=2,endpoints=6,
 new_planned_actions=4,config=pin(W/"controls/config.json"),runner=pin(W/"controls/run_fifteen_eight_family.py"),
 native_actions=0,accepted_rebuilds=0,accepted_replays=0),indent=2))
