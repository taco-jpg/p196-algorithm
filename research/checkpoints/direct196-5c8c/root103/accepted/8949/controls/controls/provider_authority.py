"""Read-only exact131 authority for BEightNineFourNineReturn.
Delegates the byte-identical124 helper on owned original metadata. No original
controller, compiler, checker, object decoder or accepted proof is invoked.
The fresh common verifies all131 actual staged source/object pairs.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
from types import ModuleType

ANCHORS = json.loads(r'''{
  "inherited_helper": {
    "bytes": 21668,
    "sha256": "956af417dcc029bdf965b6d5d30f6467dece7b2741b823b54429024fba9fb2f6",
    "blob": "5b04f1097656b25f5d9b12a327b981afe123fdf4"
  },
  "inherited_plan": {
    "bytes": 674084,
    "sha256": "78a13d85259875ea4e80842965301dd0b5f0eb72e7a1190e7e5bc5b57164d61c",
    "blob": "f81ed6e63bdc2d52e11554b006dd20f5b4b19995"
  },
  "inherited_config": {
    "bytes": 113450,
    "sha256": "01863e46c852c64d58a21c801b78802ec2ca21e76cc3c2caaca9ccbeb13257f1",
    "blob": "3d4c295719b22ac99f77db54ff96e565fc794359"
  },
  "inherited_manifest": {
    "bytes": 114131,
    "sha256": "87a98912e44eca071c51bcce8c54e84e98eeb086d056dcb8d7b96801ae2a608f",
    "blob": "d561ad0d717af27a9c63a05267f94f4d38626df7"
  },
  "inherited_providers": {
    "bytes": 650303,
    "sha256": "38d081831bc8979d6c49e8d4179db56cffedc0134867f79c16c6aa6770c058db",
    "blob": "229dd32db366c84d15c7c408b82d197cf9a7e834"
  },
  "portable_helper": {
    "bytes": 3610,
    "sha256": "0000838d399fba8e6cdf3e44ec6bc9c04765d031c888c5efe9998f9d75cb4bb9",
    "blob": "f874970dbe95e02014d6f545cd431ceb4ca8f9f5"
  },
  "baseline_helper": {
    "bytes": 7259,
    "sha256": "9e5a08bee81b2e6840a57f57307f9c6195449f0d100a75264c35dc6a295019dc",
    "blob": "34d64bc706fdd15e83ae575e452e30949262e59e"
  },
  "plan": {
    "bytes": 728661,
    "sha256": "aeebe6a18e22090b0ce4dbab9c5d3f99d7c795267a9fb28bf9f95fc0a2263409",
    "blob": "b818a8e9e17d36ce520319357373f0f5a2af5ba6"
  },
  "cp162_index": {
    "bytes": 20131,
    "sha256": "7580e21e0a8deacfffb2e22a754116a67087a8cc96ff4e49cadc1c77766b2e82",
    "blob": "fc15ba6fddd1f9128486e5299d3ee3a013d2773d"
  },
  "cp162_report": {
    "bytes": 18595,
    "sha256": "38d16cb9e24c4192973a6933d887364bfd8a7c87ec9cd44ef767c0bd0fb3ee4c",
    "blob": "33c827808648b88cccc9a41a7b3a2dbc1f537c22"
  },
  "cp162_publication": {
    "bytes": 10324,
    "sha256": "12ff69a03dc4f81d03da4348a090f1b52b34469ecf547f1c3359c59d3b6659fd",
    "blob": "c9e60662df49ec70766f1cf9ca3b0cfe8b199de5"
  },
  "base140": {
    "bytes": 783286,
    "sha256": "8cef33c81609869ecbf92fc473fa16d711d74f2405850c6fcad1ec0156f890f7",
    "blob": "fc84d0afd73ebcc4eeb968f53b0d395433916e0f"
  },
  "accepted349": {
    "bytes": 18868,
    "sha256": "411a112cb331534531cd587a60248acc7df0fb5563f002726a546423ab1f62f2",
    "blob": "d52cb86631dec4a2d9c77f51a508dd677722136e"
  },
  "accepted1018": {
    "bytes": 53319,
    "sha256": "728a1e57450269b858945fe808e31148a34050e7c8674dfc392b64b4856c90e1",
    "blob": "2c31c9083b9019e39bbb259670babe2578bddf1b"
  },
  "outcome1018": {
    "bytes": 25261,
    "sha256": "0307f7255b24912b2de360d321dbc5aea65ce658d41659830dd6e65371412920",
    "blob": "3c20d9967b32f20494a500c383c971b901e9645a"
  },
  "publication2262": {
    "bytes": 14696,
    "sha256": "622bc9ecc9ffe1b18ebd75c5e0fc21ecd6f758d6cd895a7aad85917db1bc1c8b",
    "blob": "50a6a93460e93990a72cce9bc6d816f227206224"
  },
  "outcome2262": {
    "bytes": 11258,
    "sha256": "6be0c169daa1d13fb49219af10aa5b0c6904ac2ea162006eb077377636cfca35",
    "blob": "db5ffd741b2aa59e8ca35763a0964dc7ea112c61"
  },
  "registry2262": {
    "bytes": 1762,
    "sha256": "db89cb47cafa6bcbb4e4fc0f4b040c1da2f8da64dc57bcc397c7ba6811200ea2",
    "blob": "59afcdd71f12e5c4b3347df70776c3918ab80f8a"
  },
  "completion2262": {
    "relative_path": "completion.json",
    "bytes": 1125,
    "sha256": "7edc911e77ba01d3db8e8241e72a91cab18c9a2dd713a2e07ffb798957f3b17b",
    "git_blob": "dd88635ef3a96363c620599986612ddc24c20606",
    "prior_remote": null
  }
}''')
TARGET = "P196.Direct196Overflow.BEightNineFourNineReturn"
M2262 = "P196.Direct196Overflow.BTwoTwoSixTwoObstruction"
M349 = "P196.Direct196Overflow.BThreeFourNineReturn"
M1018 = "P196.Direct196Overflow.BTenEighteenZeroNineReturn"
CP = (
 "P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineBalances",
 "P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction",
)
BASE_EXTRA = (
 "P196.Actual196TwoFourteenPZeroPrehistory",
 "P196.Actual196TwoFourteenPZeroAOneObstruction",
)
ACTIONS = ("strict-build", "official-same-object-replay",
           "imported-axiom-audit", "full-type-audit")
ROOTS = {"349":"input/accepted349", "1018":"input/accepted1018",
         "2262":"input/accepted2262"}

def _normal(p):
    return {"bytes":p["bytes"], "sha256":p["sha256"],
            "git_blob":p.get("git_blob", p.get("blob"))}

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    def require(ok,message):
        ok=bool(ok)
        need(ok,message)
        if not ok:
            raise ValueError(message)
    W=Path(W)
    require(not W.is_symlink(),"authority root is a symlink")
    W=W.resolve()

    def owned(relative):
        require(isinstance(relative,str) and relative!="",
                "authority relative path is missing")
        rel=PurePosixPath(relative)
        require(not rel.is_absolute() and ".." not in rel.parts
                and "\\" not in relative,"authority path escapes its root")
        q=W
        for part in rel.parts:
            q=q/part
            require(not q.is_symlink(),"authority metadata symlink forbidden")
        require(q.resolve().is_relative_to(W),"authority path escapes owned root")
        return q

    def ref(relative,p):
        return dict(relative_path=relative,**_normal(p))

    def read(e,expected=None):
        require(isinstance(e,dict) and "relative_path" in e,
                "authority file pointer is incomplete")
        p=_normal(e)
        require(type(p["bytes"]) is int and p["bytes"]>=0
                and isinstance(p["sha256"],str) and len(p["sha256"])==64
                and isinstance(p["git_blob"],str) and len(p["git_blob"])==40,
                "authority file identity is incomplete")
        if expected is not None:
            require(p==_normal(expected),"immutable authority pin differs")
        b=owned(e["relative_path"]).read_bytes()
        actual={"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
                "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
        require(actual==p,"authority whole file identity differs")
        exact(b,p)
        return b

    def load(e,expected=None):
        return json.loads(read(e,expected))

    def fixed(relative,key):
        return load(ref(relative,ANCHORS[key]))

    def same_tuple(a,b):
        return all(_normal(a[k])==_normal(b[k]) for k in ("source","object"))

    a=C["provider_authority"]
    require(a["inherited_root"]=="input/inherited13911"
            and a["exact_parent_roots"]==ROOTS,"owned authority roots differ")
    require(a["accepted_dependency_rebuilds"]==a["accepted_dependency_replays"]
            ==C["accepted_proof_replays"]==0,"provider proof boundary differs")
    helper_pins=[]
    def collect(v):
        if isinstance(v,dict):
            if "bytes" in v and "sha256" in v:
                helper_pins.append(_normal(v))
            else:
                for child in v.values():
                    collect(child)
        elif isinstance(v,list):
            for child in v:
                collect(child)
    collect(a["inherited_helpers"])
    helper_keys=("inherited_helper","portable_helper","baseline_helper")
    require(len(helper_pins)==3 and
            {json.dumps(x,sort_keys=True) for x in helper_pins}==
            {json.dumps(_normal(ANCHORS[k]),sort_keys=True) for k in helper_keys},
            "literal inherited helper metadata differs")
    paths=[n for n in ("input/source_packet/dependency_plan.json",
                      "input/source_packet/DEPENDENCIES.json")
           if owned(n).is_file()]
    require(paths,"frozen8949 source plan is missing")
    plans=[fixed(n,"plan") for n in paths]
    plan=plans[0]
    require(all(p==plan for p in plans),"frozen source plan aliases disagree")
    require(plan["provider_count"]==131 and plan["graph_count"]==132
            and plan["target"]["module"]==TARGET,"frozen131/132 scope differs")

    root=a["inherited_root"]
    oldC=fixed(root+"/controls/config.json","inherited_config")
    oldP=fixed(root+"/input/providers.json","inherited_providers")
    oldManifest=fixed(root+"/controls/manifest.json","inherited_manifest")
    oldMF={r["relative_path"]:r for r in oldManifest["files"]}
    require(len(oldMF)==len(oldManifest["files"]),"inherited manifest duplicate paths")
    require(_normal(oldMF["controls/config.json"])==_normal(ANCHORS["inherited_config"])
            and _normal(oldMF["input/providers.json"])==_normal(ANCHORS["inherited_providers"]),
            "inherited manifest does not bind original config/providers")
    require(len(oldP["providers"])==124 and
            all(plan["providers"].get(n)==r for n,r in oldP["providers"].items()),
            "inherited124 provider records changed")
    require(set(plan["providers"])-set(oldP["providers"])==
            set(CP+BASE_EXTRA+(M349,M1018,M2262)),"exact seven additions differ")
    for field in ("runtime","limits","allowed_axioms"):
        require(C[field]==P[field]==plan[field]==oldC[field]==oldP[field],
                "runtime/limits/allowed axioms differ")
    require(plan["limits"]=={"seconds_per_action":1200,
            "address_space_bytes":8589934592,"threads":1},
            "current four-gate resource limits differ")
    require(C["runtime_paths"]["compiler"]==str(L)==oldC["runtime_paths"]["compiler"]
            and C["runtime_paths"]["checker"]==str(K)==oldC["runtime_paths"]["checker"]
            and C["runtime_paths"]["official_root"]==oldC["runtime_paths"]["official_root"],
            "current retained runtime paths differ")
    require(_normal(C["runtime_manifest"])==_normal(oldC["runtime_manifest"])
            and C["original_runtime_manifest"]==oldC["original_runtime_manifest"],
            "original runtime identity history differs")

    helper_bytes={}
    for filename,key in (("provider_authority.py","inherited_helper"),
                         ("portable_authority.py","portable_helper"),
                         ("baseline120_authority.py","baseline_helper")):
        rel="controls/"+filename
        require(_normal(oldMF[rel])==_normal(ANCHORS[key]),
                "inherited helper manifest pin differs")
        helper_bytes[filename]=read(ref(root+"/"+rel,ANCHORS[key]))
    inherited=ModuleType("_p196_8949_exact124_authority")
    inherited.__file__=str(owned(root+"/controls/provider_authority.py"))
    exec(compile(helper_bytes["provider_authority.py"],inherited.__file__,"exec"),
         inherited.__dict__)
    inherited_result=inherited.verify_provider_authority(
        oldC,oldP,owned(root),R,L,K,exact,require,sha,pin)
    require(inherited_result["status"]=="EXACT124_PROVIDER_AUTHORITY_VERIFIED_READ_ONLY"
            and inherited_result["providers"]==124,
            "literal inherited authority did not verify")

    require(len(P["providers"])==131 and set(P["providers"])==set(plan["providers"]),
            "active provider set differs")
    require(all(P["providers"][n]==r for n,r in plan["providers"].items()
                if n!=M2262),"one of the130 old provider rows changed")
    original2262=plan["providers"][M2262]
    require(original2262["object"] is None and original2262["acceptance"] is None
            and original2262["verification_status"]=="SOURCE_PEER_COMPLETE_NATIVE_PENDING"
            and plan["pending_providers"]==[M2262],
            "frozen pending2262 provenance was changed")
    graph=plan["graph"]
    nodes=set(plan["providers"])|{TARGET}
    order=plan["topological_order"]
    require(set(graph)==nodes and len(order)==len(set(order))==132
            and set(order)==nodes,"complete132-node graph differs")
    position={n:i for i,n in enumerate(order)}
    require(graph[TARGET]==plan["target"]["imports"] and
            all(graph[n]==r["imports"] for n,r in plan["providers"].items()),
            "provider graph/import identity differs")
    for n,deps in graph.items():
        for d in deps:
            require(d in ("Lean","Std") or
                    (d in nodes and position[d]<position[n]),
                    "graph is missing a dependency or is not topological")
    reached=set()
    def visit(n):
        if n in ("Lean","Std") or n in reached:
            return
        reached.add(n)
        for d in graph[n]:
            visit(d)
    visit(TARGET)
    require(reached==nodes,"active scope contains an unreachable provider")
    require(len(C["targets"])==1 and C["targets"][0]["module"]==TARGET,
            "current target scope differs")
    target=C["targets"][0]
    for field in ("source","audit"):
        require(_normal(target[field])==_normal(plan["target"][field]),
                "current selected source/audit differs")
    for field in ("imports","full_theorem_assertions","definition_signatures",
                  "definition_body_assertions","theorem_endpoints","definition_endpoints"):
        require(target[field]==plan["target"][field],"current full public scope differs")
    require(set(C["retained_acceptances"])=={M349,M1018,M2262},
            "direct retained acceptance selection differs")

    # Authenticate existing CP162 metadata/carrier text; never decode or restore.
    cp=fixed("input/cp162/index.json","cp162_index")
    restored=fixed("input/cp162/restoration_report.json","cp162_report")
    published=fixed("input/cp162/publication_receipt.json","cp162_publication")
    require(cp["native_actions"]==cp["accepted_provider_rebuilds"]
            ==cp["accepted_provider_replays"]==0,"CP162 recovery boundary differs")
    require(len(cp["providers"])==2 and
            {r["module"] for r in cp["providers"]}==set(CP),
            "CP162 exact two-provider inventory differs")
    cpfiles={}
    for f in cp["files"]:
        ident=_normal(f)
        require(ident["git_blob"] not in cpfiles,"CP162 duplicate physical pin")
        require(f["path"]=="blobs/"+ident["git_blob"]+".txt",
                "CP162 physical input path differs")
        cpfiles[ident["git_blob"]]=read(ref("input/cp162/"+f["path"],f))
    require(len(cpfiles)==13,"CP162 original thirteen physical inputs differ")
    require(restored["status"]=="RESTORED_EXACT_TWO_CP162_PROVIDERS"
            and restored["provider_count"]==2
            and restored["verified_physical_inputs"]==13
            and _normal(restored["index"])==_normal(ANCHORS["cp162_index"]),
            "CP162 restoration report differs")
    require(restored["new_native_actions"]==restored["new_compilations"]
            ==restored["new_replays"]==restored["new_admissions"]==0
            and restored["historical_fourth_gate_imputed"] is False
            and restored["canonical_adoption_imputed"] is False,
            "CP162 restoration qualification was upgraded")
    restored_rows={r["module"]:r for r in restored["records"]}
    published_rows={r["module"]:r for r in published["providers"]}
    require(set(restored_rows)==set(published_rows)==set(CP)
            and published["provider_count"]==2,
            "CP162 published/restored provider set differs")
    published_metadata={r["name"]:r for r in published["original_metadata"]}
    require(_normal(published_metadata["index.json"])==_normal(ANCHORS["cp162_index"])
            and _normal(published_metadata["restoration_report.json"])
                ==_normal(ANCHORS["cp162_report"]),
            "CP162 publication metadata join differs")
    duplicate_refs=[]
    for row in cp["providers"]:
        m=row["module"]
        require(plan["providers"][m]==row,"CP162 original provider row changed")
        original=row["authority"]["original_record"]
        gate_pin=_normal(original["original_result"])
        require(gate_pin["git_blob"] in cpfiles,"CP162 original result absent")
        gate=json.loads(cpfiles[gate_pin["git_blob"]])
        require(gate["status"]=="PASSED" and gate["target"]["module"]==m
                and _normal(gate["target"]["source"])==_normal(row["source"])
                and _normal(gate["object"])==_normal(row["object"]),
                "CP162 original source/object acceptance differs")
        require(gate["stages"]==original["stages"] and len(gate["stages"])==3
                and tuple(x["name"] for x in gate["stages"])==
                    ("strict-build","official-replay","imported-audit"),
                "CP162 original three stages differ")
        for action in gate["stages"]:
            require(action["status"]=="passed" and action["exit_code"]==0
                    and action["wall_timeout"] is False
                    and action["limits"]=={"address_space_bytes":8589934592,
                        "cpu_seconds":1200,"wall_seconds":1210,"threads":1},
                    "CP162 original three-gate result or limits differ")
            log_pin=_normal(action["log_pin"])
            require(log_pin["git_blob"] in cpfiles and
                    hashlib.sha256(cpfiles[log_pin["git_blob"]]).hexdigest()
                    ==log_pin["sha256"],"CP162 original log body differs")
        require(gate["same_object_unchanged"] is True
                and gate["input_files_unchanged"] is True
                and gate["provider_compilations"]==gate["provider_replays"]==0,
                "CP162 original same-object boundary differs")
        rr=restored_rows[m]
        require(same_tuple(rr,row) and rr["imports"]==row["imports"]
                and rr["original_authority"]==row["authority"]
                and rr["original_gate_count"]==3
                and rr["new_native_actions"]==rr["new_compilations"]
                    ==rr["new_replays"]==rr["new_math_credit"]==0
                and rr["historical_fourth_gate_imputed"] is False
                and rr["canonical_adoption_imputed"] is False,
                "CP162 restored tuple/qualification differs")
        pr=published_rows[m]
        require(same_tuple(pr,row) and pr["original_gate_count"]==3
                and _normal(pr["original_result"])==gate_pin
                and _normal(pr["exact_object_transport"])
                    ==_normal(row["exact_object_transport"])
                and pr["historical_fourth_gate_imputed"] is False
                and pr["canonical_adoption_imputed"] is False,
                "CP162 published tuple/qualification differs")
        duplicate=original.get("duplicate_execution_incident")
        if duplicate is not None:
            require(_normal(duplicate)["git_blob"] in cpfiles
                    and pr["duplicate_execution_incident"] is not None
                    and _normal(pr["duplicate_execution_incident"])==_normal(duplicate)
                    and rr["original_duplicate_incident_preserved"] is True
                    and original["original_primary_acceptance_unchanged"] is True,
                    "CP162 duplicate011 disclosure was dropped")
            duplicate_refs.append(_normal(duplicate))
    require(duplicate_refs,"CP162 duplicate011 disclosure is absent")

    # These are literal existing base140 records, including the original3 gates.
    base=fixed("input/extension_authority/base140.json","base140")
    for m in BASE_EXTRA:
        row=plan["providers"][m]
        require(row==base["providers"][m],"base140 historical provider row changed")
        original=row["accepted_origin"]
        e=original["evidence"]
        require(same_tuple(row,original) and row["imports"]==original["imports"]
                and e["kind"]=="ORIGINAL_RESEARCH_THREE_GATES_1210S"
                and e["module"]==m and same_tuple(e,row)
                and e["same_object"] is True
                and e["full_type_gate_imputed"] is False
                and e["canonical_adoption_imputed"] is False,
                "original historical authority was upgraded")
        require(len(e["stages"])==3 and all(
            x["exit_code"]==0 and x["wall_seconds"]==1210
            for x in e["stages"]),"original three-gate historical metadata differs")

    def actions_ok(actions,m,obj):
        require(len(actions)==4 and tuple(x["name"] for x in actions)==ACTIONS,
                "original four-action ordering differs")
        for x in actions:
            require(x["status"]=="passed" and x["exit_code"]==0
                    and x["wall_timeout"] is False
                    and x["cpu_limit_seconds"]==x["wall_limit_seconds"]==1200
                    and x["address_space_limit_bytes"]==8589934592
                    and x["LEAN_NUM_THREADS"]=="1",
                    "original four-action success/resources differ")
        strict,replay,imported,full=actions
        require("-j1" in strict["command"]
                and "-DwarningAsError=true" in strict["command"]
                and "-o" in strict["command"]
                and strict["command"][strict["command"].index("-o")+1]==obj["path"]
                and len(replay["command"])==2 and replay["command"][1]==m,
                "original strict/same-object replay binding differs")
        require(all(x["command"][0]==strict["command"][0]
                    and "-j1" in x["command"]
                    and "-DwarningAsError=true" in x["command"]
                    for x in (imported,full)),
                "original audit command contract differs")
        require(len({x["LEAN_PATH"] for x in actions})==1,
                "original four actions used different libraries")

    def index_action_pins(index,actions,prefix):
        files={r["path"]:r for r in index["files"]}
        require(len(files)==len(index["files"]),"accepted export duplicate file paths")
        for action in actions:
            record=files[prefix+action["name"]+".json"]
            log=files[prefix+action["name"]+".log"]
            require(type(record["bytes"]) is int and record["bytes"]>0
                    and len(_normal(record)["git_blob"])==40
                    and len(record["sha256"])==64
                    and log["sha256"]==action["log_sha256"],
                    "accepted index original action/log pins differ")
        return files

    e349=C["retained_acceptances"][M349]
    require(e349["acceptance_index"]["relative_path"]==
            ROOTS["349"]+"/acceptance_index.json","349 index path differs")
    i349=load(e349["acceptance_index"],ANCHORS["accepted349"])
    r349=plan["providers"][M349]
    require(r349==base["providers"][M349] and i349["module"]==M349
            and same_tuple(i349,r349) and _normal(i349["audit"])==_normal(r349["audit"]),
            "349 selected reproduction source/audit/object differs")
    require(i349["status"]=="COMPLETE_NEW_FOUR_GATE_REPRODUCTION_EVIDENCE"
            and i349["prior_run_raw_records"]=="LOST_NOT_RECONSTRUCTED"
            and i349["new_mathematical_credit"] is False
            and i349["theorems"]==i349["predicates"]==1
            and set(i349["endpoints"])==set(r349["axioms"]),
            "349 reproduction label or endpoint scope changed")
    actions_ok(i349["actions"],M349,i349["object"])
    f349=index_action_pins(i349,i349["actions"],"context/stage/attempt/")
    require(_normal(f349["context/stage/attempt/outcome.json"])
                ==_normal(i349["original_outcome"])
            and _normal(f349["context/full1.audit.lean"])==_normal(i349["audit"])
            and _normal(f349["context/stage/sources/"+M349.replace(".","/")+".lean"])
                ==_normal(i349["source"]),
            "349 original export source/audit/outcome index join differs")

    e1018=C["retained_acceptances"][M1018]
    require(e1018["acceptance_index"]["relative_path"]==
            ROOTS["1018"]+"/acceptance_index.json"
            and e1018["outcome"]["relative_path"]==ROOTS["1018"]+"/outcome.json",
            "1018 retained evidence paths differ")
    i1018=load(e1018["acceptance_index"],ANCHORS["accepted1018"])
    q1018=load(e1018["outcome"],ANCHORS["outcome1018"])
    require(i1018["status"]=="ONE_ACCEPTED_TARGET_SNAPSHOT"
            and len(i1018["accepted"])==1
            and i1018["batch_completion_status_not_asserted"] is True
            and i1018["other_target_execution_status_not_inferred"] is True
            and i1018["accepted_supplier_builds"]
                ==i1018["accepted_supplier_replays"]==0,
            "1018 one-target qualification was widened")
    item=i1018["accepted"][0]
    r1018=plan["providers"][M1018]
    require(item["module"]==q1018["module"]==M1018
            and _normal(item["outcome"])==_normal(ANCHORS["outcome1018"])
            and same_tuple(item["record"],r1018) and same_tuple(q1018,r1018)
            and _normal(item["record"]["audit"])==_normal(q1018["audit"])
            and q1018["imports"]==r1018["imports"]
            and q1018["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
            and q1018["all_actions"]==4
            and item["actions"]==q1018["actions"],
            "1018 complete original acceptance join differs")
    require(q1018["runtime"]==plan["runtime"]
            and i1018["limits"]==plan["limits"]
            and i1018["allowed_axioms"]==plan["allowed_axioms"]
            and q1018["full_theorem_assertions"]==item["full_theorems"]==2
            and q1018["definition_signatures"]==item["predicate_bodies"]==2
            and q1018["axiom_endpoint_count"]==4
            and q1018["axioms"]==item["record"]["axioms"]
            and all(set(xs)<=set(plan["allowed_axioms"])
                    for xs in q1018["axioms"].values())
            and q1018["accepted_dependency_compilation"] is False
            and q1018["accepted_dependency_replay"] is False,
            "1018 original runtime/public scope/provider boundary differs")
    actions_ok(q1018["actions"],M1018,q1018["object"])
    f1018=index_action_pins(i1018,q1018["actions"],
        "stage/attempts/BTenEighteenZeroNineReturn/attempt01/")
    require(_normal(f1018["stage/attempts/BTenEighteenZeroNineReturn/attempt01/outcome.json"])
                ==_normal(ANCHORS["outcome1018"])
            and _normal(f1018["sources/"+M1018.replace(".","/")+".lean"])
                ==_normal(r1018["source"]),
            "1018 original source/outcome export pin differs")

    # The sole active-row change binds actual2262; the frozen source plan stays pending.
    e=C["retained_acceptances"][M2262]
    root2262=ROOTS["2262"]
    copied={}
    for f in e["files"]:
        relative=f["relative_path"]
        require(relative.startswith(root2262+"/") and relative not in copied,
                "2262 copied metadata path is duplicated or outside its owned root")
        require(not relative.endswith(".olean"),
                "raw provider objects belong to fresh common, not old metadata reads")
        copied[relative]=f
        read(f)

    def copied_json(key,anchor):
        f=e[key]
        require(f["relative_path"] in copied
                and _normal(copied[f["relative_path"]])==_normal(f),
                "2262 evidence pointer is absent from copied files")
        return load(f,ANCHORS[anchor])

    q=copied_json("outcome","outcome2262")
    registry=copied_json("registry","registry2262")
    done=copied_json("completion","completion2262")
    publication=fixed(root2262+"/publication_map.json","publication2262")
    pubfiles={r["relative_path"]:r for r in publication["payloads"]}
    require(len(pubfiles)==publication["payload_count"]==19
            and publication["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
            and publication["native_actions_by_publisher"]==0
            and publication["provider_rebuilds"]==publication["provider_replays"]==0,
            "2262 actual publication boundary differs")
    require(set(registry)=={M2262},"2262 original accepted registry differs")
    accepted=registry[M2262]
    active=P["providers"][M2262]
    require(set(active)==set(original2262)
            and {k for k in active if active[k]!=original2262[k]}==
                {"object","verification_status","acceptance"},
            "2262 changes fields beyond the exact three-field addendum")
    require(active["object"]==accepted["object"]
            and active["verification_status"]=="SCOPED_RESEARCH_ACCEPTANCE",
            "2262 active object/status differs")
    binding=active["acceptance"]
    require(set(binding)=={"kind","outcome","registry","completion",
                          "original_accepted_record","publication_map"}
            and binding["kind"]=="ACTUAL_ALL_FOUR_REQUIRED_GATES"
            and binding["original_accepted_record"]==accepted
            and _normal(binding["publication_map"])==_normal(ANCHORS["publication2262"]),
            "2262 additive acceptance binding differs")
    for name in ("outcome","registry","completion"):
        require(_normal(binding[name])==_normal(e[name])
                and binding[name]["relative_path"]==e[name]["relative_path"],
                "2262 acceptance pointer is not the exact owned evidence")
    addendum=json.loads(owned("input/accepted2262_addendum.json").read_bytes())
    require(addendum["original_row"]==original2262
            and addendum["selected_row"]==active
            and len(addendum["changed_fields"])==3
            and set(addendum["changed_fields"])==
                {"object","verification_status","acceptance"},
            "2262 explicit row addendum differs")
    require(q["module"]==M2262 and q["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
            and q["all_actions"]==4 and q["imports"]==original2262["imports"],
            "2262 actual acceptance is incomplete")
    for field in ("source","audit","object"):
        require(_normal(q[field])==_normal(accepted[field])
                ==_normal(active[field]),"2262 source/audit/object tuple differs")
        if field!="object":
            require(any(_normal(f)==_normal(q[field]) for f in copied.values()),
                    "2262 selected source/audit body is not copied")
    require(_normal(e["audit"])==_normal(q["audit"]),"2262 audit pointer differs")
    parentC=load(ref(root2262+"/controls/config.json",q["contract"]))
    parentM=load(ref(root2262+"/controls/manifest.json",q["control_manifest"]))
    parentP=load(ref(root2262+"/input/providers.json",q["input_closure"]))
    require(len(parentP["providers"])==108 and all(
        n in P["providers"] and same_tuple(row,P["providers"][n])
        and row["imports"]==P["providers"][n]["imports"]
        for n,row in parentP["providers"].items()),
        "2262 original108 dependency tuple closure differs")
    parentMF={r["relative_path"]:r for r in parentM["files"]}
    require(len(parentMF)==len(parentM["files"]),"2262 original manifest duplicate path")
    require(len(parentC["targets"])==1
            and parentC["targets"][0]["module"]==M2262,
            "2262 original target selection differs")
    pt=parentC["targets"][0]
    require(_normal(parentMF["controls/config.json"])==_normal(q["contract"])
            and _normal(parentMF[pt["source_path"]])==_normal(q["source"])
            and _normal(parentMF[pt["audit_path"]])==_normal(q["audit"])
            and _normal(parentMF["controls/"+Path(q["runner"]["path"]).name])
                ==_normal(q["runner"])
            and _normal(parentMF["input/runtime_readiness.json"])
                ==_normal(q["runtime_readiness"]),
            "2262 original frozen manifest binding differs")
    require(parentC["runtime"]==q["runtime"]==plan["runtime"]
            and parentC["limits"]==plan["limits"]
            and parentC["allowed_axioms"]==plan["allowed_axioms"],
            "2262 original runtime/limits/axioms differ")
    require(done["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
            and done["targets"]==[M2262] and done["successful_proof_actions"]==4
            and _normal(done["accepted_registry"])==_normal(e["registry"])
            and _normal(done["control_manifest"])==_normal(q["control_manifest"]),
            "2262 original completion does not bind registry/manifest")
    require(q["full_theorem_assertions"]==done["full_theorem_assertions"]
            ==pt["full_theorem_assertions"]==2
            and q["definition_signatures"]==done["definition_signatures"]
            ==pt["definition_signatures"]==0
            and done["definition_body_assertions"]==pt["definition_body_assertions"]==0
            and q["axiom_endpoint_count"]==done["axiom_endpoint_count"]==2,
            "2262 full public counts differ")
    require(q["theorem_endpoints"]==pt["theorem_endpoints"]
            and q["definition_endpoints"]==pt["definition_endpoints"]==[]
            and q["axioms"]==accepted["axioms"]
            and set(q["axioms"])==set(pt["endpoints"])
            and all(set(xs)<=set(plan["allowed_axioms"])
                    for xs in q["axioms"].values()),
            "2262 original endpoint/axiom contract differs")
    actions_ok(q["actions"],M2262,q["object"])
    require(len(e["actions"])==4,"2262 four copied action/log pairs absent")
    prefix="attempts/BTwoTwoSixTwoObstruction/attempt01/"
    for old,slot in zip(q["actions"],e["actions"]):
        for key,suffix in (("record",".json"),("log",".log")):
            f=slot[key]
            require(f["relative_path"] in copied
                    and _normal(copied[f["relative_path"]])==_normal(f)
                    and _normal(f)==_normal(pubfiles[prefix+old["name"]+suffix]),
                    "2262 original action/log physical publication pin differs")
        action=load(slot["record"])
        log=read(slot["log"])
        require(action==old and hashlib.sha256(log).hexdigest()==old["log_sha256"],
                "2262 complete original action JSON/log differs")
    require(q["actions"][0]["command"][0]==parentC["runtime_paths"]["compiler"]
            and q["actions"][1]["command"]==
                [parentC["runtime_paths"]["checker"],M2262],
            "2262 original compiler/checker invocation differs")
    require(q["accepted_dependency_compilation"] is False
            and q["accepted_dependency_replay"] is False
            and done["accepted_dependency_compilations"]
                ==done["accepted_dependency_replays"]==0,
            "2262 original accepted-provider proof boundary changed")

    return {
        "status":"EXACT131_PROVIDER_AUTHORITY_VERIFIED_READ_ONLY",
        "inherited_providers":124,"additional_cp162_providers":2,
        "additional_base140_historical_providers":2,
        "labeled_349_reproduction":True,"accepted_1018_core_only":True,
        "actual_2262_addendum":True,"providers":131,"graph_nodes":132,
        "inherited_authority":inherited_result,
        "historical_gate_count_preserved":3,"historical_wall_seconds_preserved":1210,
        "historical_fourth_gate_imputed":False,"canonical_adoption_imputed":False,
        "cp162_duplicate011_disclosure_preserved":True,
        "new_native_actions":0,"accepted_provider_rebuilds":0,"accepted_provider_replays":0,
        "object_decodes_or_restorations":0,
        "qualification":"349/1018 action records and log pins are authenticated through their exact complete original indices; no absent raw original349 records are reconstructed. 2262 action JSON/log bodies and the inherited124 authority are verified from owned exact metadata."
    }
