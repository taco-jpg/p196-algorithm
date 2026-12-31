"""Exact132 authority for BSixFourteenFifteenFourth, read-only.
The literal126 portable/baseline verifiers run on owned original metadata.
Six original completed supplier records are authenticated; no old controller,
native action, provider proof, object decoder or restoration is invoked.
Fresh common separately verifies all132 staged source/object pairs.
"""
import hashlib
import json
import sys
from pathlib import Path, PurePosixPath
from types import ModuleType

ANCHORS = json.loads(r'''{
  "plan": {
    "bytes": 847123,
    "sha256": "fc8ae09a1ad019ab49e3d88692ef23d47e0557be2dd45c61daa174b6bbe01c4c",
    "git_blob": "9517cb2361dafbf003c6d2739e1a5589798d78dc"
  },
  "portable_helper": {
    "bytes": 4956,
    "sha256": "4e444c356cce2bdd4bff8d0b3374b8dfcc2b1ba7181cc0b1a9c82efce6a3ef13",
    "blob": "5402da52649ae9d99163dcc338c4620359ebefa7"
  },
  "baseline_helper": {
    "bytes": 7259,
    "sha256": "9e5a08bee81b2e6840a57f57307f9c6195449f0d100a75264c35dc6a295019dc",
    "blob": "34d64bc706fdd15e83ae575e452e30949262e59e"
  },
  "inherited_config": {
    "bytes": 37770,
    "sha256": "247a2d57819414814295f9d5390b5f27280d2dd011ca9bf943555fb46f793c47",
    "blob": "7e3fc1c67d99198d48b9b678b97f5b207790d825"
  },
  "inherited_manifest": {
    "bytes": 66869,
    "sha256": "8ee976cd4fcfe19e9194dca16e6c96cad26d05c5919683d97ad221439eac5ebe",
    "blob": "6214ba22c009a2099fc78a43bdb4ba6cac2aa529"
  },
  "inherited_providers": {
    "bytes": 687383,
    "sha256": "bd7d4d037a82595a0aa29f388b369e106c28881a07c3cf9d3bbc361bc031f069",
    "blob": "b666929d8644b6fef930c6cae09a0d1fc68dcff7"
  },
  "parents": {
    "1518": {
      "outcome": {
        "bytes": 12714,
        "sha256": "2f8abead1d0612ef7fd30bcc5b901602c45e40662825a67d539a9168a28207b7",
        "git_blob": "de9c1c73221a9654dd5627ea95e1809a18f81a7d"
      },
      "registry": {
        "bytes": 2318,
        "sha256": "aaa80f9f37526962454b4c1ade939875ecac1977b175bcdbebe5c56cbc444c28",
        "git_blob": "00ffcde3d203c62b8454e97206764048b9f1e392"
      },
      "completion": {
        "bytes": 1154,
        "sha256": "c18535bb04c4fd27ecaa750b4228e73211a13ead707fc7a19de5d9b6a15fbc52",
        "git_blob": "fbe0405719275d073ab67e3914e78e50a9161ccc"
      }
    },
    "1670": {
      "outcome": {
        "bytes": 12244,
        "sha256": "c724e14b044063e63885841aaa66eb00c3215690b5b63b69ba4ca427463b4d11",
        "git_blob": "9cd3868010123e21ec2a65f7be4392121ac65c70"
      },
      "registry": {
        "bytes": 2242,
        "sha256": "498fa2ad3b6981ae5a97b01d9b73c49b5f412e0f17bdb0e1905ca88bfc5f760a",
        "git_blob": "2e0ed2b954f05f282f8828895dbf36f903aa5f03"
      },
      "completion": {
        "bytes": 1140,
        "sha256": "560a1bb0a8a53efa3756ca6a506ef7bf2d9f86b37e282b896cad84a82808e830",
        "git_blob": "98fe1c18404c7b29b50cd3f9bf76bdd3f4b37598"
      }
    },
    "1616": {
      "outcome": {
        "bytes": 12123,
        "sha256": "069912357404bf5f897b5e09d9db35d3982cc0fe2a28f8d75bc322d161d9d492",
        "git_blob": "ae69beecb3a6e748ed9feb6d5dec63a3819f3b65"
      },
      "registry": {
        "bytes": 2082,
        "sha256": "882c35da7944a7a6034c889881a861562030fc13bef47476cb929a71fdf3995e",
        "git_blob": "3ec64fac7b7d0600cde8e0c90807b513a3ef3d17"
      },
      "completion": {
        "bytes": 1148,
        "sha256": "6e7cf273ce09196c1349468357ebe83911cfad3044c159e98e49a03fff72c00d",
        "git_blob": "250dc133a2c916a0eb2156937069024d0bfcde1f"
      }
    },
    "61414": {
      "outcome": {
        "bytes": 11924,
        "sha256": "888dfcc31ffbac0e73acd33835ef871b3d5302aeb52b71daa3abf71b9c29c279",
        "git_blob": "2aee9f9461977a76edfc386ca6dc706d52b9536a"
      },
      "registry": {
        "bytes": 1993,
        "sha256": "7b80043c0c858b3979818a2684a787bd09b2196dabc040827534f0d8325c83c9",
        "git_blob": "d6c6bef6ec945498ff25af0e37879cc89f243260"
      },
      "completion": {
        "bytes": 1157,
        "sha256": "19330be3dd6e69c8936e2b6ab2106798cc7a28fcf16b647794a29d09561f2d54",
        "git_blob": "b32c76dea8fd5e8b17ac7a3ad8251c2d6e179535"
      }
    },
    "composer": {
      "outcome": {
        "bytes": 13080,
        "sha256": "a9140f18c0ece8915c99c6b7bf3db56b6248fe8fca28331973bf4d32ea48232b",
        "git_blob": "29b023ff0adc885afb73ab0e8451f6d0110c5201"
      },
      "registry": {
        "bytes": 2073,
        "sha256": "5da5f91ff9a15af3bd32cb6034e2cfa0fa336828a9b6aaaba54d382688370620",
        "git_blob": "db7fc811bae2e107a389a828c41993ee2341589f"
      },
      "completion": {
        "bytes": 1162,
        "sha256": "52e37c8355f64984e9682b20384df825c6cab8053ada604ed9649c4abe0d3b50",
        "git_blob": "2f7cb9f21fd085fce02875d359c741b5457cf65e"
      }
    },
    "61415": {
      "outcome": {
        "bytes": 34654,
        "sha256": "352a9b77a657f588cc0f426f957e44529eff88c0f7fd3ad8f6988ac4e773089a",
        "git_blob": "aedd010c0c280b5e2bd8d452122617ff66d3ccd8"
      },
      "registry": {
        "bytes": 1963,
        "sha256": "321584e819ca7a4e388f867641bea14d03e7f0c4847cfba24d25a7e4b4be1f81",
        "git_blob": "0b6d579c59dd5484ab86776a01d36a42c5d57ad8"
      },
      "completion": {
        "bytes": 1138,
        "sha256": "0efe1526c394335aca392396680ffded1c08a81bd43e2844d299636aec9df683",
        "git_blob": "030545d79e149f6a2aa72cc4055634076972e855"
      }
    }
  },
  "frozen_plan": {
    "bytes": 839486,
    "sha256": "da0452c1b5b6bf72d07a6c6e4183f6f206232dc8303645a4edd5523937535d78",
    "git_blob": "9aa7eee554e9671f4b84ca7dc17fc6052dc58c99"
  }
}''')
TARGET = 'P196.Direct196Overflow.BSixFourteenFifteenFourth'
PARENTS = {'1518': ('P196.Direct196Overflow.BFifteenEightFamilyReturn', 97, 4, 2), '1670': ('P196.Direct196Overflow.BSixteenSevenZero', 125, 5, 0), '1616': ('P196.Direct196Overflow.BSixteenSixteenReturn', 126, 3, 2), '61414': ('P196.Direct196Overflow.BSixFourteenFourteenReturn', 97, 2, 2), 'composer': ('P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn', 129, 2, 2), '61415': ('P196.Direct196Overflow.BSixFourteenFifteenReturn', 99, 2, 2)}
ROOTS = {tag:"input/accepted"+tag for tag in PARENTS}
ACTION_NAMES = ("strict-build","official-same-object-replay",
                "imported-axiom-audit","full-type-audit")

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
    require(authority["inherited_root"]=="input/inherited1616"
            and authority["exact_parent_roots"]==ROOTS,
            "owned132 authority roots differ")
    require(authority["accepted_dependency_rebuilds"]
            ==authority["accepted_dependency_replays"]
            ==C["accepted_proof_replays"]==0,"accepted-proof boundary differs")
    advertised=[]
    def collect(v):
        if isinstance(v,dict):
            if "bytes" in v and "sha256" in v:
                advertised.append(normal(v))
            else:
                for value in v.values():
                    collect(value)
        elif isinstance(v,list):
            for value in v:
                collect(value)
    collect(authority["inherited_helpers"])
    expected_helpers=[normal(ANCHORS[k])
                      for k in ("portable_helper","baseline_helper")]
    require(len(advertised)==2 and
            {json.dumps(x,sort_keys=True) for x in advertised}==
            {json.dumps(x,sort_keys=True) for x in expected_helpers},
            "two literal inherited helper pins differ")

    plan_paths=[n for n in ("input/selected_dependency_plan.json",)
                if owned(n).is_file()]
    require(plan_paths,"immutable132 selected plan missing")
    plans=[fixed(n,"plan") for n in plan_paths]
    plan=plans[0]
    require(all(p==plan for p in plans),"source-plan aliases disagree")
    require(plan["provider_count"]==132 and plan["p196_node_count"]==133
            and plan["target"]["module"]==TARGET,"exact132/133 target scope differs")
    require(P["providers"]==plan["providers"] and len(P["providers"])==132,
            "selected132 provider records changed")
    frozen=fixed("input/source_packet/dependency_plan.json","frozen_plan")
    require(len(frozen["providers"])==131
            and all(P["providers"].get(n)==r for n,r in frozen["providers"].items())
            and set(P["providers"])-set(frozen["providers"])
                =={PARENTS["61415"][0]},"frozen131 plus sole actual61415 changed")
    require(plan["selection_join"]["original_pending_parents"]==frozen["pending_parents"]
            and plan["pending_parent_count"]==0 and plan["pending_parents"]=={}
            and plan["target"]==frozen["target"] and plan["graph"]==frozen["graph"]
            and plan["topological_order"]==frozen["topological_order"],
            "historical pending labels or current source graph changed")
    require(set(C["retained_acceptances"])==
            {spec[0] for spec in PARENTS.values()},
            "exact six direct retained acceptances differ")

    inherited=authority["inherited_root"]
    oldC=fixed(inherited+"/controls/config.json","inherited_config")
    oldP=fixed(inherited+"/input/providers.json","inherited_providers")
    oldM=fixed(inherited+"/controls/manifest.json","inherited_manifest")
    mf={r["relative_path"]:r for r in oldM["files"]}
    require(len(mf)==len(oldM["files"]),"original126 manifest has duplicate paths")
    require(normal(mf["controls/config.json"])
                ==normal(ANCHORS["inherited_config"])
            and normal(mf["input/providers.json"])
                ==normal(ANCHORS["inherited_providers"]),
            "original126 manifest config/providers binding differs")
    require(len(oldP["providers"])==126
            and all(P["providers"].get(n)==row for n,row in oldP["providers"].items())
            and set(P["providers"])-set(oldP["providers"])==
                {spec[0] for spec in PARENTS.values()},
            "literal126 plus six exact suppliers differs")
    require(oldC["retained_acceptances"]=={},
            "original126 retained scoped supplier set changed")
    for key in ("runtime","limits","allowed_axioms"):
        require(C[key]==P[key]==plan[key]==oldC[key]==oldP[key],
                "shared runtime/limits/axioms differ")
    require(C["limits"]==dict(seconds_per_action=1200,
                address_space_bytes=8589934592,threads=1),
            "current four-gate limits differ")
    require(str(L)==C["runtime_paths"]["compiler"]
                ==oldC["runtime_paths"]["compiler"]
            and str(K)==C["runtime_paths"]["checker"]
                ==oldC["runtime_paths"]["checker"]
            and C["runtime_paths"]["official_root"]
                ==oldC["runtime_paths"]["official_root"],
            "retained runtime paths differ")
    require(normal(C["runtime_manifest"])==normal(oldC["runtime_manifest"])
            and C["original_runtime_manifest"]==oldC["original_runtime_manifest"],
            "retained original runtime identity differs")

    def old_file(relative,expected=None):
        require(relative in mf,"required original126 metadata is not frozen")
        if expected is not None:
            require(normal(mf[relative])==normal(expected),
                    "original126 metadata pin differs")
        return read(ref(inherited+"/"+relative,mf[relative]))

    oldA=oldC["portable_recovery_authority"]
    required={"input/baseline120.json","input/original84.json",
              "input/portable136.json","input/runtime_readiness.json"}
    for key in ("scope_copy","priority9_result","extra_recovery_index",
                "portable136","decoder_repair_history"):
        e=oldA[key]
        required.add(e["relative_path"])
        require(normal(mf[e["relative_path"]])==normal(e),
                "original126 authority receipt differs from manifest")
    for key in ("provider_result","runtime_report","runtime_manifest"):
        e=oldA["baseline120"][key]
        required.add(e["relative_path"])
        require(normal(mf[e["relative_path"]])==normal(e),
                "original120 authority receipt differs from manifest")
    for e in oldA["additional_historical_gates"].values():
        required.add(e["relative_path"])
        require(normal(mf[e["relative_path"]])==normal(e),
                "original historical gate pin differs from manifest")
    old_bytes={relative:old_file(relative) for relative in sorted(required)}
    P120=json.loads(old_bytes["input/baseline120.json"])
    PORT=json.loads(old_bytes["input/portable136.json"])
    OLD=json.loads(old_bytes["input/original84.json"])
    require(normal(mf["input/baseline120.json"])
                ==normal(oldA["baseline120"]["selection"]),
            "literal120 selected input differs")
    helper_bodies={}
    for filename,key in (("portable_authority.py","portable_helper"),
                         ("baseline120_authority.py","baseline_helper")):
        require(normal(mf["controls/"+filename])==normal(ANCHORS[key]),
                "original126 helper differs from its manifest")
        helper_bodies[filename]=read(
            ref("controls/"+filename,ANCHORS[key]))
    # Load only the two immutable pure definitions, never the old common/runner.
    baseline_module=ModuleType("baseline120_authority")
    baseline_module.__file__=str(owned("controls/baseline120_authority.py"))
    exec(compile(helper_bodies["baseline120_authority.py"],
                 baseline_module.__file__,"exec"),baseline_module.__dict__)
    saved=sys.modules.get("baseline120_authority")
    sys.modules["baseline120_authority"]=baseline_module
    try:
        portable_module=ModuleType("_p196_61415fourth_literal126")
        portable_module.__file__=str(owned("controls/portable_authority.py"))
        exec(compile(helper_bodies["portable_authority.py"],
                     portable_module.__file__,"exec"),portable_module.__dict__)
        portable_module.verify_portable_authority(
            oldC,oldP,P120,PORT,OLD,owned(inherited),R,L,K,
            exact,require,sha,pin)
    finally:
        if saved is None:
            sys.modules.pop("baseline120_authority",None)
        else:
            sys.modules["baseline120_authority"]=saved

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
                require(tag=="composer" and kind=="audit",
                        "unexpected missing top-level parent identity")
            if kind!="object":
                require(any(normal(f)==normal(original[kind]) for f in copied.values()),
                        "accepted parent source/audit body missing")
        require(normal(e["audit"])==normal(original["audit"]),
                "retained selected audit pointer differs")
        if tag in ("1518","1670","1616"):
            require(row["origin"]=="CURRENT_SCOPED_RESEARCH_FOUR_GATE_ACCEPTANCE"
                    and row["retained_status"]=="SCOPED_RESEARCH_ACCEPTANCE"
                    and normal(row["outcome"])==normal(expected["outcome"])
                    and row["actions"]==outcome["actions"]
                    and row["axioms"]==outcome["axioms"],
                    "original CURRENT_SCOPED complete action record changed")
            for field in ("full_theorem_assertions","definition_signatures","axiom_endpoint_count"):
                require(row[field]==original[field]==outcome[field],
                        "original CURRENT_SCOPED public counts changed")
            require(row["accepted_provider_rebuilds"]==row["accepted_provider_replays"]==0,
                    "original CURRENT_SCOPED no-replay qualification changed")
        elif tag=="composer":
            require(row["evidence"]["original_registry_record"]==original
                    and normal(row["evidence"]["original_outcome"])==normal(expected["outcome"])
                    and normal(row["evidence"]["original_registry"])==normal(expected["registry"]),
                    "original thin-composer evidence format changed")
        else:
            require(tag in ("61414","61415") and row["original_accepted_record"]==original,
                    "original accepted-record format changed")
            for kind in ("outcome","registry","completion"):
                require(normal(row["evidence"][kind])==normal(expected[kind]),
                        "original accepted-record evidence identity differs")
            action_summary=[{key:x[key] for key in ("name","exit_code","status","log_sha256")}
                            for x in outcome["actions"]]
            require(row["evidence"]["original_actions"]==action_summary,
                    "original accepted-record action summary differs")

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
        # Entire original tables remain frozen; their wrappers need not be identical.
        joins=json.loads(owned("input/parent_metadata_joins.json").read_bytes())["parents"][tag]
        require(joins["metadata_whole_row_mismatches"]==[
                    n for n,r in parentP["providers"].items() if P["providers"][n]!=r],
                "original parent metadata-format difference inventory changed")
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

    return dict(status="EXACT132_PROVIDER_AUTHORITY_VERIFIED_READ_ONLY",
                providers=132,graph_nodes=133,literal_inherited_providers=126,
                additional_original_four_gate_suppliers=6,
                original_accepted_suppliers=accepted,
                inherited_portable_helper=normal(ANCHORS["portable_helper"]),
                inherited_baseline_helper=normal(ANCHORS["baseline_helper"]),
                historical_three_gate_qualifications_preserved=True,
                historical_fourth_gate_imputed=False,
                canonical_adoption_imputed=False,
                new_native_actions=0,accepted_provider_rebuilds=0,
                accepted_provider_replays=0,object_decodes_or_restorations=0)
