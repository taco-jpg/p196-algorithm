"""Exact132 authority for6105; pure original130 plus two original acceptances."""
import hashlib,json
from pathlib import Path, PurePosixPath
from types import ModuleType
ANCHORS=json.loads(r'''{
  "frozen_plan": {
    "bytes": 733277,
    "sha256": "6c4c44d2d6215a9290d4df96ff2d3f314a58aedd4f3408cd0914d9f8f4255a13",
    "git_blob": "4db571c6e23f5458fce0836e18d005653b41fb87"
  },
  "old_helper": {
    "bytes": 26606,
    "sha256": "c5859827c6cec6f1f8b82d63d0c25352daa08ba84c153646405e5f2a0f155587",
    "git_blob": "cb5ef867fa4ebcc2499875bf623b869b9c2a02c4"
  },
  "old_config": {
    "bytes": 153446,
    "sha256": "d4838d9928e312bbb7296ea72c53ba69aefac85ff5bbfed9a6b6868b6a200e1b",
    "git_blob": "cfa59337be0ebee01a603a719a39777eb69eb00f"
  },
  "old_manifest": {
    "bytes": 132977,
    "sha256": "aa3fffbd9daa84eaebff131b75b9038f7419a7d7404ab20a030b2ce83e858ffe",
    "git_blob": "644f9cffbcfa9e37089a4a239cec0da69cf2de5d"
  },
  "old_providers": {
    "bytes": 706724,
    "sha256": "ad06224bfec281a34e889c652bb136c0314b98d7e0726ece8731e74f59a76906",
    "git_blob": "3e82f127f56a57ea34ed6589de1c95e64144ee24"
  },
  "parents": {
    "13011": {
      "module": "P196.Direct196Overflow.BThirteenZeroElevenReturn",
      "outcome": {
        "bytes": 60125,
        "sha256": "6b1b1445a7b8edc8f3023229333c24721e3b7b1eedd7f3307f04d28d2f27dfe1",
        "git_blob": "3f50bbe1bc6a375d135e59706ca038a4d48c4f1d"
      },
      "registry": {
        "bytes": 1936,
        "sha256": "da2ff3f55b40056fbdc7013d3c8f9486eaaedb20d7ccbbbf2340422df9250b54",
        "git_blob": "2199e61ec33b952625427a1be4caa972a6c435d8"
      },
      "completion": {
        "bytes": 1139,
        "sha256": "73a4acf15f6030701e6d316f9bb4ab979294ac3ebd47249aec575e8639918858",
        "git_blob": "5b6dfcf824445f2ff33a462a45e7bb22587a9f72"
      }
    },
    "352": {
      "module": "P196.Direct196Overflow.BThreeFiveTwoFourthBound",
      "outcome": {
        "bytes": 35028,
        "sha256": "f869bb9cff562051dd67a76c4631e672d40456940234e3e0f931188e5e5c476e",
        "git_blob": "52d611448e567e284f2bd3c6761b6af27f40c1df"
      },
      "registry": {
        "bytes": 1617,
        "sha256": "2a19306d383429bb87e2ffc952c5047f946abcda11674ea0742df035b9b8d5f9",
        "git_blob": "6840d8c61d931d9015b6dd70de2da8d0fb32e9f6"
      },
      "completion": {
        "bytes": 1138,
        "sha256": "1f260400f122d637a4a4bcacfbf0167f72054e66cb0b40ca31c42172c261d6a6",
        "git_blob": "70c6fe39983180ef628ce094f8ff653d2b566ceb"
      }
    }
  }
}''')
TARGET="P196.Direct196Overflow.BSixTenFiveFourthReturn"
PARENTS={"13011":("P196.Direct196Overflow.BThirteenZeroElevenReturn",130,2,2),
         "352":("P196.Direct196Overflow.BThreeFiveTwoFourthBound",124,1,0)}
ROOTS={tag:"input/accepted"+tag for tag in PARENTS}
ACTION_NAMES=("strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit")
def normal(p):
    return dict(bytes=p["bytes"],sha256=p["sha256"],
                git_blob=p.get("git_blob",p.get("blob")))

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
                "authority relative path missing")
        rel=PurePosixPath(relative)
        require(not rel.is_absolute() and ".." not in rel.parts
                and "\\" not in relative,"authority path escapes owned root")
        path=W
        for part in rel.parts:
            path=path/part
            require(not path.is_symlink(),"authority metadata symlink forbidden")
        require(path.resolve().is_relative_to(W),"authority path escapes owned root")
        return path

    def ref(relative,e):
        return dict(relative_path=relative,**normal(e))

    def read(e,expected=None):
        require(isinstance(e,dict) and "relative_path" in e,
                "authority file pointer incomplete")
        identity=normal(e)
        require(type(identity["bytes"]) is int and identity["bytes"]>=0
                and isinstance(identity["sha256"],str)
                and len(identity["sha256"])==64
                and isinstance(identity["git_blob"],str)
                and len(identity["git_blob"])==40,"authority identity incomplete")
        if expected is not None:
            require(identity==normal(expected),"immutable authority pin differs")
        raw=owned(e["relative_path"]).read_bytes()
        actual=dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),
            git_blob=hashlib.sha1(
                b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest())
        require(actual==identity,"authority whole-file identity differs")
        exact(raw,identity)
        return raw

    def load(e,expected=None):
        return json.loads(read(e,expected))

    def fixed(relative,key):
        return load(ref(relative,ANCHORS[key]))

    authority=C["provider_authority"]
    require(authority["inherited_root"]=="input/inherited13011"
            and authority["exact_parent_roots"]==ROOTS
            and authority["pending_join_path"]=="input/pending_parent_acceptance_join.json",
            "exact132 owned authority roots differ")
    require(authority["accepted_dependency_rebuilds"]==authority["accepted_dependency_replays"]
            ==C["accepted_proof_replays"]==0,"accepted-proof boundary changed")
    plan=fixed("input/source_packet/dependency_plan.json","frozen_plan")
    require(plan["accepted_provider_count"]==130 and len(plan["accepted_providers"])==130
            and plan["pending_parent_count"]==2 and plan["graph_count"]==133
            and plan["target"]["module"]==TARGET,"frozen6105 scope changed")
    modules={spec[0] for spec in PARENTS.values()}
    require(set(plan["pending_parents"])==modules and len(P["providers"])==132
            and all(P["providers"].get(n)==r for n,r in plan["accepted_providers"].items())
            and set(P["providers"])-set(plan["accepted_providers"])==modules,
            "literal130 plus two actual parents differs")
    require(set(C["retained_acceptances"])==modules,"two direct parent descriptors differ")
    joins=json.loads(owned(authority["pending_join_path"]).read_bytes())
    require(set(joins)==modules,"two pending-to-actual joins missing")
    inherited=authority["inherited_root"]
    oldC=fixed(inherited+"/controls/config.json","old_config")
    oldP=fixed(inherited+"/input/providers.json","old_providers")
    oldM=fixed(inherited+"/controls/manifest.json","old_manifest")
    require(oldP["providers"]==plan["accepted_providers"],"original130 whole provider table differs")
    mf={r["relative_path"]:r for r in oldM["files"]}
    require(len(mf)==len(oldM["files"]),"original130 manifest duplicate paths")
    for rel,key in (("controls/config.json","old_config"),("input/providers.json","old_providers"),("controls/provider_authority.py","old_helper")):
        require(normal(mf[rel])==normal(ANCHORS[key]),"original130 manifest identity differs")
    advertised=[]
    def collect(value):
        if isinstance(value,dict):
            if "bytes" in value and "sha256" in value:advertised.append(normal(value))
            else:
                for v in value.values():collect(v)
        elif isinstance(value,list):
            for v in value:collect(v)
    collect(authority["inherited_helpers"])
    require(normal(ANCHORS["old_helper"]) in advertised,"literal130 helper not pinned")
    for key in ("runtime","limits","allowed_axioms"):
        require(C[key]==P[key]==plan[key]==oldC[key]==oldP[key],"runtime/limit/axiom contract changed")
    require(C["limits"]==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),"four-gate limits changed")
    require(str(L)==C["runtime_paths"]["compiler"]==oldC["runtime_paths"]["compiler"]
            and str(K)==C["runtime_paths"]["checker"]==oldC["runtime_paths"]["checker"]
            and C["runtime_paths"]["official_root"]==oldC["runtime_paths"]["official_root"],
            "inherited runtime paths changed")
    require(normal(C["runtime_manifest"])==normal(oldC["runtime_manifest"])
            and C["original_runtime_manifest"]==oldC["original_runtime_manifest"],
            "original runtime manifest identities changed")
    helper=read(ref(inherited+"/controls/provider_authority.py",ANCHORS["old_helper"]))
    old=ModuleType("_p196_6105_literal130")
    old.__file__=str(owned(inherited+"/controls/provider_authority.py"))
    exec(compile(helper,old.__file__,"exec"),old.__dict__)
    inherited_result=old.verify_provider_authority(oldC,oldP,owned(inherited),R,L,K,exact,require,sha,pin)
    require(inherited_result["status"]=="EXACT130_PROVIDER_AUTHORITY_VERIFIED_READ_ONLY"
            and inherited_result["providers"]==130 and inherited_result["graph_nodes"]==131
            and inherited_result["historical_three_gate_qualifications_preserved"] is True
            and inherited_result["historical_fourth_gate_imputed"] is False,
            "literal130 pure authority result differs")
    nodes=set(P["providers"])|{TARGET}
    graph=plan["graph"]
    order=plan["topological_order"]
    require(set(graph)==nodes and len(order)==len(set(order))==133
            and set(order)==nodes,"complete133-node graph differs")
    positions={n:i for i,n in enumerate(order)}
    require(graph[TARGET]==plan["target"]["imports"]
            and all(graph[n]==row["imports"] for n,row in P["providers"].items()),
            "literal graph/import declarations differ")
    for n,deps in graph.items():
        for dependency in deps:
            require(dependency in ("Lean","Std") or
                    (dependency in nodes and positions[dependency]<positions[n]),
                    "source graph missing dependency or not topological")
    reached=set()
    def visit(n):
        if n in ("Lean","Std") or n in reached:
            return
        reached.add(n)
        for dependency in graph[n]:
            visit(dependency)
    visit(TARGET)
    require(reached==nodes,"132 provider selection is not minimal")
    require(len(C["targets"])==1 and C["targets"][0]["module"]==TARGET,
            "current singleton selection differs")
    target=C["targets"][0]
    for field in ("source","audit"):
        require(normal(target[field])==normal(plan["target"][field]),
                "current selected source/audit differs from frozen plan")
    for field in ("imports","full_theorem_assertions","definition_signatures",
                  "definition_body_assertions"):
        require(target[field]==plan["target"][field],
                "current full public target contract differs")

    accepted={}
    for tag,(module,provider_count,full_count,predicate_count) in PARENTS.items():
        parent_root=ROOTS[tag]
        e=C["retained_acceptances"][module]
        row=P["providers"][module]
        expected=ANCHORS["parents"][tag]
        require(e["original_row"]==plan["pending_parents"][module]
                and e["selected_row"]==row
                and joins[module]["original_row"]==e["original_row"]
                and joins[module]["selected_row"]==row,
                "whole pending and selected rows are not retained additively")
        require(row["status"]=="EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE",
                "actual parent selection qualification changed")
        require(all(row[k]==v for k,v in e["original_row"].items() if k!="status"),
                "pending source/audit/import/public fields changed")
        copied={}
        for f in e["files"]:
            relative=f["relative_path"]
            require(relative.startswith(parent_root+"/")
                    and relative not in copied,
                    "copied accepted-parent metadata path differs")
            require(not relative.endswith(".olean"),
                    "raw parent objects belong to fresh common")
            copied[relative]=f
            read(f)

        def retained(key):
            f=e[key]
            require(f["relative_path"] in copied
                    and normal(copied[f["relative_path"]])==normal(f),
                    "retained evidence pointer is not copied")
            return load(f,expected[key])

        outcome=retained("outcome")
        registry=retained("registry")
        completion=retained("completion")
        require(set(registry)=={module},"original parent registry scope differs")
        original=registry[module]
        require(outcome["module"]==module
                and outcome["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
                and outcome["all_actions"]==4
                and outcome["imports"]==row["imports"],
                "parent is not the exact completed scoped acceptance")
        for kind in ("source","audit","object"):
            require(normal(original[kind])==normal(outcome[kind]),
                    "parent original source/audit/object differs")
            if kind in row:
                require(normal(row[kind])==normal(original[kind]),
                        "selected provider source/audit/object differs")
            else:
                require(False,
                        "unexpected missing top-level parent identity")
            if kind!="object":
                require(any(normal(f)==normal(original[kind]) for f in copied.values()),
                        "accepted parent source/audit body missing")
        require(normal(e["audit"])==normal(original["audit"]),
                "retained selected audit pointer differs")
        require(row["original_accepted_record"]==original,"whole original accepted record changed")
        for kind in ("outcome","registry","completion"):
            require(normal(row["evidence"][kind])==normal(expected[kind]),"selected original evidence identity differs")
        summary=[{k:x[k] for k in ("name","exit_code","status","log_sha256")} for x in outcome["actions"]]
        require(row["evidence"]["original_actions"]==summary,"original four-action summary differs")

        def control_copy(relative,expected_pin):
            relative=parent_root+"/"+relative
            require(relative in copied
                    and normal(copied[relative])==normal(expected_pin),
                    "original parent control metadata is not copied exactly")
            return load(copied[relative],expected_pin)

        parentC=control_copy("controls/config.json",outcome["contract"])
        parentM=control_copy("controls/manifest.json",outcome["control_manifest"])
        parentP=control_copy("input/providers.json",outcome["input_closure"])
        require(len(parentP["providers"])==provider_count and all(
                    n in P["providers"] and
                    all(normal(P["providers"][n][k])==normal(r[k]) for k in ("source","object"))
                    and P["providers"][n]["imports"]==r["imports"]
                    for n,r in parentP["providers"].items()),
                "original parent source/object/import triples differ")
        differences={n for n,r in parentP["providers"].items() if P["providers"][n]!=r}
        expected_differences=({"P196.Direct196Overflow.BThirteenNineNineReturn",
                               "P196.Direct196Overflow.BSixFourteenFourteenReturn"}
                              if tag=="352" else set())
        require(differences==expected_differences,"original parent metadata representation set changed")
        for n in differences:
            prior=parentP["providers"][n];selected=P["providers"][n]
            require(prior["original_accepted_record"]==selected["original_accepted_record"]
                    and normal(prior["audit"])==normal(selected["audit"]),
                    "different wrappers do not bind the same accepted record/audit")
            require(prior["origin"]==selected["origin"]=="EXISTING_ROOT95_SCOPED_ACCEPTANCE",
                    "different wrappers changed accepted qualification")
            for k in ("outcome","registry","completion"):
                require(normal(prior["evidence"][k])==normal(selected["evidence"][k]),
                        "different wrappers changed original acceptance evidence")
            require(prior["evidence"]["original_actions"]==selected["evidence"]["original_actions"],
                    "different wrappers changed original actions")
            require(prior["evidence"]["qualification"]=="Existing original four-gate receipt only. No new provider proof action, replay, object read or acceptance upgrade."
                    and selected["evidence"]["qualification"]=="Original completed four gates retained as metadata; no native/provider replay or original-object read in source preparation.",
                    "different source-only wrapper qualifications changed")
            prior_copy=json.loads(json.dumps(prior));selected_copy=json.loads(json.dumps(selected))
            prior_copy["evidence"].pop("qualification");selected_copy["evidence"].pop("qualification")
            require(prior_copy==selected_copy,"unexpected parent wrapper difference beyond retained qualification prose")
        require(len(parentC["targets"])==1
                and parentC["targets"][0]["module"]==module,
                "original parent target selection differs")
        pt=parentC["targets"][0]
        pmf={r["relative_path"]:r for r in parentM["files"]}
        require(len(pmf)==len(parentM["files"]),
                "original parent manifest has duplicate paths")
        require(normal(pmf["controls/config.json"])
                    ==normal(outcome["contract"])
                and normal(pmf["input/providers.json"])
                    ==normal(outcome["input_closure"]),
                "original parent frozen config/providers identity differs")
        for kind,rel in (("source",pt["source_path"]),
                         ("audit",pt["audit_path"])):
            require(normal(pt[kind])==normal(outcome[kind])
                    and normal(pmf[rel])==normal(outcome[kind]),
                    "original parent frozen selected body differs")
        require(normal(pmf["controls/"+Path(outcome["runner"]["path"]).name])
                    ==normal(outcome["runner"])
                and normal(pmf["input/runtime_readiness.json"])
                    ==normal(outcome["runtime_readiness"]),
                "original runner/readiness identity differs")
        require(parentC["runtime"]==outcome["runtime"]==plan["runtime"]
                and parentC["limits"]==plan["limits"]
                and parentC["allowed_axioms"]==plan["allowed_axioms"],
                "accepted parent runtime/limits/axioms differ")
        require(outcome["full_theorem_assertions"]
                    ==original["full_theorem_assertions"]
                    ==pt["full_theorem_assertions"]
                    ==completion["full_theorem_assertions"]==full_count
                and outcome["definition_signatures"]
                    ==original["definition_signatures"]
                    ==pt["definition_signatures"]
                    ==completion["definition_signatures"]==predicate_count
                and pt["definition_body_assertions"]
                    ==completion["definition_body_assertions"]==predicate_count
                and outcome["axiom_endpoint_count"]
                    ==original["axiom_endpoint_count"]
                    ==completion["axiom_endpoint_count"]
                    ==full_count+predicate_count,
                "accepted parent complete public counts differ")
        require(outcome["theorem_endpoints"]==pt["theorem_endpoints"]
                and outcome["definition_endpoints"]==pt["definition_endpoints"]
                and outcome["axioms"]==original["axioms"]
                and set(outcome["axioms"])==set(pt["endpoints"])
                and all(set(xs)<=set(plan["allowed_axioms"])
                        for xs in outcome["axioms"].values()),
                "accepted parent complete endpoint/axiom binding differs")
        require(completion["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
                and completion["targets"]==[module]
                and completion["successful_proof_actions"]==4
                and normal(completion["accepted_registry"])==normal(e["registry"])
                and normal(completion["control_manifest"])
                    ==normal(outcome["control_manifest"]),
                "original completion does not bind actual registry/manifest")

        actions=outcome["actions"]
        require(len(actions)==len(e["actions"])==4
                and tuple(x["name"] for x in actions)==ACTION_NAMES,
                "four original action records differ")
        for old,slot in zip(actions,e["actions"]):
            for kind in ("record","log"):
                f=slot[kind]
                require(f["relative_path"] in copied
                        and normal(copied[f["relative_path"]])==normal(f),
                        "original action/log pointer missing from copied metadata")
            record=load(slot["record"])
            raw_log=read(slot["log"])
            require(record==old
                    and hashlib.sha256(raw_log).hexdigest()==old["log_sha256"],
                    "whole original action JSON/log differs")
            require(old["status"]=="passed" and old["exit_code"]==0
                    and old["wall_timeout"] is False
                    and old["cpu_limit_seconds"]==old["wall_limit_seconds"]==1200
                    and old["address_space_limit_bytes"]==8589934592
                    and old["LEAN_NUM_THREADS"]=="1",
                    "original four-gate success or resource contract differs")
        strict,replay,imported,full=actions
        require(strict["command"][0]==parentC["runtime_paths"]["compiler"]
                and "-j1" in strict["command"]
                and "-DwarningAsError=true" in strict["command"]
                and "-o" in strict["command"]
                and strict["command"][strict["command"].index("-o")+1]
                    ==outcome["object"]["path"]
                and replay["command"]==
                    [parentC["runtime_paths"]["checker"],module],
                "original strict and same-object replay selection differs")
        require(all(x["command"][0]==parentC["runtime_paths"]["compiler"]
                    and "-j1" in x["command"]
                    and "-DwarningAsError=true" in x["command"]
                    for x in (imported,full)),
                "original audit command contract differs")
        object_library=str(Path(outcome["object"]["path"]).parents[
            len(module.split("."))-1])
        require(all(x["LEAN_PATH"]==object_library for x in actions),
                "original four gates do not use the same accepted object library")
        require(outcome["accepted_dependency_compilation"] is False
                and outcome["accepted_dependency_replay"] is False
                and completion["accepted_dependency_compilations"]
                    ==completion["accepted_dependency_replays"]==0,
                "original no-provider-replay boundary changed")
        accepted[module]=dict(
            original_outcome=normal(expected["outcome"]),
            original_registry=normal(expected["registry"]),
            original_completion=normal(expected["completion"]),
            original_provider_count=provider_count,
            full_theorem_assertions=full_count,
            predicate_bodies=predicate_count,
            successful_original_actions=4,
            new_provider_rebuilds=0,new_provider_replays=0)

    return dict(status="EXACT132_6105_AUTHORITY_VERIFIED_READ_ONLY",providers=132,graph_nodes=133,
                literal_original130=inherited_result,additional_original_four_gate_suppliers=2,
                original_accepted_suppliers=accepted,original_pending_rows_retained=True,
                historical_three_gate_qualifications_preserved=True,
                historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,
                new_native_actions=0,accepted_provider_rebuilds=0,
                accepted_provider_replays=0,provider_object_reads=0,object_decodes_or_restorations=0)
