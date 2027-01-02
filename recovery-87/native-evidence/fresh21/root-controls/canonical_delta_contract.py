#!/usr/bin/env python3
"""Fresh eight-module addition and its exact thirteen current source dependencies."""
from pathlib import PurePosixPath
import hashlib
import importlib.util
import re

COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}

def common():
    from pathlib import Path
    path=Path(__file__).with_name("public_common.py");raw=path.read_bytes()
    observed={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if observed!=COMMON_PIN:raise ValueError("Exact unchanged public utility source")
    spec=importlib.util.spec_from_file_location("canonical_delta_common",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
C=common()

COUNTS={"closure_modules": 21, "dependency_modules": 13, "new_lean_leaves": 8496, "new_modules": 8, "new_native_inputs": 8506, "new_registry_fragments": 703, "new_registry_projects": 4, "old_lean_leaves": 8484, "old_modules": 7780, "old_native_inputs": 8494, "old_registry_fragments": 699, "original_axiom_queries": 56, "physical_additions": 20, "native_additions": 12, "public_declarations": 330}
EXTERNALS={"Std"}
RESOURCE_POLICY={"address_space_bytes": 8589934592, "cpu_seconds_per_native_call": 1200, "inherited_replay_keys": 0, "job_wall_seconds": 20880, "lean_threads": 1, "replay_batch_size": 1, "replay_chunk_size": 1, "replay_jobs": 1, "setup_wall_seconds": 900, "stack_bytes": 67108864, "verifier_wall_seconds": 18480, "wall_seconds_per_native_call": 1200}
OBJECT_BOUNDS={"max_file_bytes": 2147483648, "max_files": 65536, "max_total_bytes": 68719476736}
FIXED_INPUTS={".gitattributes": {"bytes": 390, "git_blob": "f5bbd814e78f0b5b1a056a7f1dcbda6b0a670b63", "sha256": "14173dda5d00ac20f071d80d0a57c49d0cf4cfa940f194f497142dd118982623"}, "AGENTS.md": {"bytes": 6353, "git_blob": "e592eaaa39c430cc2a705f5cf823cef16bd6695c", "sha256": "26680a668613b6a950a02eabe8311a259dd861655e57ae261afde6c9eb050f73"}, "lean/lake-manifest.json": {"bytes": 110, "git_blob": "19485dc48aa0645b1ff30ed261b6d5c4eafdd19e", "sha256": "93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331"}, "lean/lakefile.toml": {"bytes": 105, "git_blob": "c042d94099d3a864983ba27e588b25363f244414", "sha256": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647"}, "lean/lean-toolchain": {"bytes": 25, "git_blob": "7aca1d8a939cc24c413eddd793671cdce7070b74", "sha256": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"}, "reproduction/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/ImportedAudit.lean": {"bytes": 3622, "git_blob": "4788923898e26d131e631844cb5717aeb750710a", "sha256": "b3516acc29bb14aeea14c2566af2eab19f26fbc7e3037502f30a335aa644b798"}, "reproduction/digit-carry/carry-profiles/one-low-two-back-boundary/ImportedAudit.lean": {"bytes": 7078, "git_blob": "bc4686317db58b3802ab00761f16a46c8464cadb", "sha256": "a541a57420bdfdda620543f261817b40cc4379eef909075f4e1ec3c9129c14ad"}, "reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean": {"bytes": 2160, "git_blob": "c126d9bf80fb9d2a39ebe2ae3f42a9369eb77237", "sha256": "0e98743d506727bd78e94d2ab759f9d6b5baa082e99d80f07e2e0ea08b9fdb82"}, "reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/fourteen-support/ImportedAudit.lean": {"bytes": 5883, "git_blob": "0c1d77b0fddc7e5aef7ae2f4cfe0578688962c68", "sha256": "d1ab25e998c6de014aa346b32ab44900d201a9e5f87e8cc4cc4e578311d05b6b"}, "reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/twelve-support/ImportedAudit.lean": {"bytes": 4591, "git_blob": "7f942f39c0383fc3292b2deb15013e042dbde59f", "sha256": "baca84416ef6a73d3382066f153ca093c0489bee664d57aa659604ccc8c4322d"}, "tools/lean_source.py": {"bytes": 2359, "git_blob": "e5be91155c1263d12742047dee17bfc1a831b411", "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"}, "tools/registry_fragments.py": {"bytes": 3107, "git_blob": "cd0b524a26a276719bf060535b98af0982169029", "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"}, "tools/verify.py": {"bytes": 32413, "git_blob": "6c525c2261e20f137f513872d695d0040adf7200", "sha256": "c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c"}}
BASELINE={"commit": "1af0b61e269cc9902fa35debff253069c07145a4", "tree": "6c29962a5626fee7563bb0c6f2474ae36d8e9d01", "lean_tree": "28c3779ea4919e5eccf9ef2e145741294867dd01", "files": 155467}
PROJECTION={"tree": "760d7b9cebd5a50ce65f47c6b84a4b9c7dbc8fc4", "lean_tree": "ef5d10b52c345b8a4f181d5bf937524cbd51fefb", "files": 155487}
TARGET={"commit": "f26e0eaea05fd05248d1d419d7f5080089a63d7f", "tree": "760d7b9cebd5a50ce65f47c6b84a4b9c7dbc8fc4", "lean_tree": "ef5d10b52c345b8a4f181d5bf937524cbd51fefb", "files": 155487}
PHYSICAL_ACTUAL={"bytes": 238245, "sha256": "32236976b374d10d8d63da090556a3a543e61d68fa2c5bdd46faff11dcb07685", "git_blob": "63153816f139fa85dab3b4810e244ae39d15e3ca"}
SOURCE_ADOPTION={"bytes": 238245, "sha256": "32236976b374d10d8d63da090556a3a543e61d68fa2c5bdd46faff11dcb07685", "git_blob": "63153816f139fa85dab3b4810e244ae39d15e3ca"}
BASELINE_INPUT_PIN={"bytes": 2519276, "sha256": "13b84afb6dc640b5fcde750605fc47c1be190083ed8b1bf70a46d825e34751f9", "git_blob": "330925948c00c54a2420a81a2d70af1bdc9a5df7"}
SOURCE_PARENT={"commit": "1af0b61e269cc9902fa35debff253069c07145a4", "tree": "6c29962a5626fee7563bb0c6f2474ae36d8e9d01", "lean_tree": "28c3779ea4919e5eccf9ef2e145741294867dd01", "files": 155467}
SOURCE_BRIDGE_ACTUAL={"bytes": 8962, "sha256": "0728e35ed9897bd48919a62590e788076f2ba4cd25f2ca4b44580e1505c77c6d", "git_blob": "bc5ffec2abc6653a129c7429949a4a1c6e0a3334"}
SOURCE_PARENT_PARENTS=["8c0192925c5b7d7a89540be016fa72994ba6a412"]
REGISTRY_MODULE_DOMAIN=["P196.DigitCarry.RunDynamics.FGGFF.InnerInsertion", "P196.Dynamics.CommonFutures.ComplementFactors.Pal5Ancestor", "P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.DuplicateSource", "P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.Even", "P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.Odd", "P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.Plus", "P196.Dynamics.CommonFutures.PalindromeSources.HighTailAlias", "P196.Dynamics.DigitSumGrowth.UniformEscape.ComplementMass", "P196.Dynamics.DigitSumGrowth.UniformEscape.SparseMass", "P196.Dynamics.RepunitQuotients.Rigidity.Padded", "P196.Foundations.LychrelDigitSums"]
PHYSICAL_OPERATIONS=[{"operation": "A", "path": "docs/audit/migrations/later-main624-eight-sources/README.md", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "2668c077e2e3286b11a8af5cc14e709b2fc3737c", "bytes": 6801}}, {"operation": "A", "path": "docs/audit/migrations/later-main624-eight-sources/SOURCE.json", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "8b281db7f809f94fae9f9382f0869d427467e42e", "bytes": 25061}}, {"operation": "A", "path": "lean/P196/DigitCarry/RunDynamics/FGGFF/InnerInsertion.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "6bc8b3dae563ea6645a8f85b212c87e42c767fa4", "bytes": 4178}}, {"operation": "A", "path": "lean/P196/Dynamics/CommonFutures/ComplementFactors/RankCrossings/DuplicateSource.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "7f5f7e59e75ee98652abcbb02c671e5d978b2dae", "bytes": 16503}}, {"operation": "A", "path": "lean/P196/Dynamics/CommonFutures/ComplementFactors/RankCrossings/Even.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "c4ba670593418fae72db0112dd88d675f3bf9dc4", "bytes": 24040}}, {"operation": "A", "path": "lean/P196/Dynamics/CommonFutures/ComplementFactors/RankCrossings/Odd.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "f4a5432b32398e2f6539f4c76fb795a2b433324b", "bytes": 33357}}, {"operation": "A", "path": "lean/P196/Dynamics/CommonFutures/ComplementFactors/RankCrossings/Plus.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "21e46de0c38199b3a29737142f2d1ea6ee6be64e", "bytes": 26083}}, {"operation": "A", "path": "lean/P196/Dynamics/CommonFutures/PalindromeSources/HighTailAlias.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "693583f1f56b3771bd798f34666d963342622466", "bytes": 10892}}, {"operation": "A", "path": "lean/P196/Dynamics/DigitSumGrowth/UniformEscape/ComplementMass.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "88ed30f883257d1d9d9743624da78bd2d388c960", "bytes": 9533}}, {"operation": "A", "path": "lean/P196/Dynamics/DigitSumGrowth/UniformEscape/SparseMass.lean", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "eefc34b5fdc18dc8ba94c6acf12f497f59cfec37", "bytes": 11532}}, {"operation": "A", "path": "lean/registry.d/digit-carry/run-dynamics/fggff/FiniteFGGFFInnerInsertion.json", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "99663b1d303b7be6c7dce365b7e02ecc8018a537", "bytes": 2698}}, {"operation": "A", "path": "lean/registry.d/dynamics/common-futures/complement-factors/FiniteComplementRankCrossings.json", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "b001ca8472ba6695bfed477565ef84761e44d74f", "bytes": 47990}}, {"operation": "A", "path": "lean/registry.d/dynamics/common-futures/palindrome-sources/HighTailPalindromeSourceAlias.json", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "ecc2285b36dec5a984c9fb1e02a7ff5d600d57e7", "bytes": 4236}}, {"operation": "A", "path": "lean/registry.d/dynamics/digit-sum-growth/uniform-escape/UniformSparseComplementMassEscape.json", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "4c64edcafc2572c1031f036d3fe005cd4973a42f", "bytes": 9700}}, {"operation": "A", "path": "research/dynamics/common-futures/complement-factors/rank-crossings/source-history/duplicate-source--a6108206ef68.lean.txt", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "a6108206ef68cb4b0709de2b0d71f0d0bbbb7d66", "bytes": 16472}}, {"operation": "A", "path": "research/dynamics/common-futures/complement-factors/rank-crossings/source-history/even--26a6227c37fd.lean.txt", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "26a6227c37fdda22cd54a1fd6953e2004b659d4c", "bytes": 24009}}, {"operation": "A", "path": "research/dynamics/common-futures/complement-factors/rank-crossings/source-history/odd--8b581dd68b60.lean.txt", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "8b581dd68b60880bf4c4f0e68facdec3ef3d1f46", "bytes": 33330}}, {"operation": "A", "path": "research/dynamics/common-futures/complement-factors/rank-crossings/source-history/plus--681857f928ca.lean.txt", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "681857f928ca306388a9e6bcfb01dc053ab2f4ae", "bytes": 26064}}, {"operation": "A", "path": "research/dynamics/common-futures/palindrome-sources/high-tail-alias/source-history/high-tail-alias--bdda11e89b43.lean.txt", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "bdda11e89b435ca8b54dcb05c45fdedd00507a0f", "bytes": 10898}}, {"operation": "A", "path": "research/dynamics/digit-sum-growth/uniform-escape/source-history/complement-mass--3e9ea72f9536.lean.txt", "before": None, "after": {"mode": "100644", "type": "blob", "git_blob": "3e9ea72f9536e4abdce585baf45b6b5062e7c1fd", "bytes": 9509}}]

def pin(value):
    return (isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
            and type(value["bytes"]) is int and 0<=value["bytes"]<=2147483648
            and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"]) is not None
            and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None)

def leaf(value):
    return (isinstance(value,dict) and set(value)=={"mode","type","git_blob","bytes"}
            and value["mode"]=="100644" and value["type"]=="blob"
            and type(value["bytes"]) is int and 0<=value["bytes"]<=2147483648
            and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None)

def path(value):
    return (isinstance(value,str) and value and not any(c in value for c in "\0\r\n\\")
            and not value.startswith("/") and PurePosixPath(value).as_posix()==value
            and all(x not in ("",".","..") for x in value.split("/")))

def sources(selection):
    return {r["module"]:r for r in selection["new_sources"]+selection["current_dependencies"]}

def new_modules(selection):
    return sorted(r["module"] for r in selection["new_sources"])

def dependency_modules(selection):
    return sorted(r["module"] for r in selection["current_dependencies"])

def validate_selection(selection):
    C.need(selection["schema"]=="p196.public-later-eight-delta.selection.v1"
           and selection["counts"]==COUNTS
           and all(type(v) is int for v in selection["counts"].values()),"Exact typed 8/13/21 source domain")
    C.need(selection["external_modules"]==sorted(EXTERNALS)
           and selection["resource_policy"]==RESOURCE_POLICY and selection["object_bounds"]==OBJECT_BOUNDS
           and selection["fixed_native_inputs"]==FIXED_INPUTS
           and selection["baseline"]==BASELINE and selection["target_projection"]==PROJECTION
           and selection["actual_source"]==TARGET and selection["physical_actual"]==PHYSICAL_ACTUAL
           and selection["Root_source_adoption"]==SOURCE_ADOPTION,
           "Exact source boundary, official inputs and unchanged resource policy")
    C.need(selection["preserved_literal_audit_paths"]==sorted(n for n in FIXED_INPUTS if n.startswith("reproduction/"))
           and len(selection["preserved_literal_audit_paths"])==5,
           "All five old audit sources remain input-bound with no delta execution credit")
    C.need(selection["baseline_lean_tree"]==BASELINE["lean_tree"]
           and selection["target_lean_tree"]==TARGET["lean_tree"],
           "Exact accepted source projection")
    C.need(selection["private_restore"] is False and selection["production_ledger_composition"] is False
           and selection["baseline7780_controls_changed"] is False
           and type(selection["original_Actions_endpoint_requests"]) is int
           and selection["original_Actions_endpoint_requests"]==0,"Public additive scope only")
    C.need(len(selection["new_sources"])==8 and len(selection["current_dependencies"])==13,
           "Complete new and existing dependency source lists")
    C.need(pin(selection["baseline_native_inventory"]) and selection["baseline_native_inventory"]==BASELINE_INPUT_PIN,
           "Whole exact current122 native inventory binding")
    C.need(selection["source_parent"]==SOURCE_PARENT and selection["source_bridge_actual"]==SOURCE_BRIDGE_ACTUAL
           and selection["source_parent_parents"]==SOURCE_PARENT_PARENTS,
           "Exact selected current122 baseline parent and its closed actual custody")
    rows=sources(selection)
    C.need(len(rows)==21 and len(new_modules(selection))==len(set(new_modules(selection)))==8
           and set(new_modules(selection)).isdisjoint(dependency_modules(selection)),"Distinct exact source owners")
    for module,row in rows.items():
        C.need(isinstance(module,str) and C.MODULE.fullmatch(module)
               and row["path"]=="lean/"+module.replace(".","/")+".lean"
               and path(row["path"]) and pin(row["source"]),"Exact module/path/source identity")
        C.need(isinstance(row["imports"],list) and all(isinstance(x,str) for x in row["imports"])
               and all(x in EXTERNALS or x in rows for x in row["imports"]),"Complete source-specific dependency closure")
    order=selection["topological_order"]
    C.need(isinstance(order,list) and len(order)==21 and set(order)==set(rows),"Complete topological order")
    visited=set()
    for module in order:
        C.need(set(rows[module]["imports"])-EXTERNALS<=visited,"Every supplier precedes its dependent")
        visited.add(module)
    declarations=[n for row in selection["new_sources"] for n in row["public_declarations"]]
    C.need(len(declarations)==len(set(declarations))==330
           and all(isinstance(n,str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+",n)
                   for n in declarations),"Exact 330 explicit public declarations")
    C.need(len(selection["registry"])==4 and len({r["project"] for r in selection["registry"]})==4,
           "Four exact complete registry additions")
    owner={name:row["module"] for row in selection["new_sources"] for name in row["public_declarations"]}
    C.need(selection["public_query_owners"]==owner,"Exact public declaration owners")
    original=[name for row in selection["new_sources"] for name in row["original_axiom_queries"]]
    C.need(len(original)==len(set(original))==56
           and all(set(row["original_axiom_queries"])<=set(row["public_declarations"])
                   for row in selection["new_sources"]),"All56 original queries preserved within330 public names")
    endpoints=[];covered=set()
    for row in selection["registry"]:
        C.need(path(row["path"]) and row["path"].startswith("lean/registry.d/")
               and row["path"].endswith(".json") and pin(row["identity"])
               and isinstance(row["contract"],dict),"Exact complete new registry fragment")
        contract=row["contract"];endpoints.extend(contract["endpoints"])
        covered.update(contract["modules"])
        C.need(set(contract["modules"])<=set(rows)
               and set(contract["roots"])<=set(new_modules(selection))
               and set(contract["endpoints"])<=set(owner)
               and all(owner[name] in contract["modules"] for name in contract["endpoints"]),
               "Source-owned public endpoints and exact closed-scope project roots")
    C.need(len(endpoints)==len(set(endpoints))==330 and set(endpoints)==set(declarations)
           and covered==set(selection["registry_module_domain"])
           and set(new_modules(selection))<=covered<=set(rows),
           "Complete four-project/public-source coverage; full transitive suppliers independently bound")
    C.need(selection["registry_module_domain"]==REGISTRY_MODULE_DOMAIN,
           "Exact source-derived eleven-module registry domain inside full21 closure")
    C.need(selection["physical_operations"]==PHYSICAL_OPERATIONS
           and len(selection["physical_operations"])==20,
           "Exact20 physical additions including eight inactive/provenance support files")
    operations=selection["operations"]
    C.need(len(operations)==12 and len({r["path"] for r in operations})==12,"Exact12 native additive operations; the full physical scope is20")
    expected={r["path"]:r["source"] for r in selection["new_sources"]}
    expected.update({r["path"]:r["identity"] for r in selection["registry"]})
    for row in operations:
        C.need(set(row)=={"operation","path","before","after"} and row["operation"]=="A"
               and row["before"] is None and row["path"] in expected and leaf(row["after"]),
               "Only exact four-key additive leaves")
        target=expected[row["path"]]
        C.need(row["after"]=={"mode":"100644","type":"blob","git_blob":target["git_blob"],"bytes":target["bytes"]},
               "Every operation binds its complete selected file")
    return rows

def validate_binding(binding,selection):
    fields={"schema","selection_status","repository","selection","baseline","target",
            "Root_source_adoption","physical_actual","source_review","issuer",
            "expected_ci_parents","expected_source_parents","expected_run_number","expected_attempt",
            "workflow_name","ci_parent","ci_tree","ci_files","expected_ci_ref","private_restore","remote_ref_writes",
            "original_Actions_endpoint_requests","whole_repository_native_acceptance"}
    C.need(isinstance(binding,dict) and set(binding)==fields,"Exact public Root binding fields")
    C.need(binding["schema"]=="p196.public-later-eight-delta.binding.v1"
           and binding["selection_status"]=="ROOT_SELECTED_PUBLIC_LATER_EIGHT_DELTA"
           and binding["issuer"]=="Root"
           and binding["repository"]=="taco-jpg/p196-algorithm"
           and all(pin(binding[k]) for k in ("selection","Root_source_adoption","physical_actual","source_review")),
           "Actual Root source, physical and independent source-review evidence required")
    for key in ("baseline","target"):
        row=binding[key]
        C.need(isinstance(row,dict) and set(row)=={"commit","tree","lean_tree","files"}
               and all(isinstance(row[k],str) and re.fullmatch("[0-9a-f]{40}",row[k])
                       for k in ("commit","tree","lean_tree"))
               and type(row["files"]) is int and row["files"]>0,"Typed exact actual snapshot")
    C.need(binding["baseline"]==BASELINE
           and binding["target"]==TARGET
           and binding["physical_actual"]==PHYSICAL_ACTUAL and binding["Root_source_adoption"]==SOURCE_ADOPTION
           and binding["target"]["files"]==SOURCE_PARENT["files"]+20
           and binding["baseline"]["commit"]!=binding["target"]["commit"],
           "Only the exact reviewed20-addition physical source projection")
    C.need(type(binding["expected_ci_ref"]) is str
           and re.fullmatch(r"refs/heads/[A-Za-z0-9][A-Za-z0-9._/-]*",binding["expected_ci_ref"]) is not None
           and ".." not in binding["expected_ci_ref"] and "//" not in binding["expected_ci_ref"]
           and binding["expected_ci_ref"]!="refs/heads/main",
           "Exact separately selected existing non-main CI ref; no ref writer")
    for key in ("expected_ci_parents","expected_source_parents"):
        parents=binding[key]
        C.need(type(parents) is list and 1<=len(parents)<=2 and len(set(parents))==len(parents)
               and all(type(p) is str and re.fullmatch("[0-9a-f]{40}",p) for p in parents),
               "Explicit exact ordered native commit parents")
    C.need(all(type(binding[key]) is str and re.fullmatch("[0-9a-f]{40}",binding[key])
               for key in ("ci_parent","ci_tree"))
           and type(binding["ci_files"]) is int and binding["ci_files"]>0,
           "Exact complete current CI beforeimage descriptor")
    C.need(binding["expected_source_parents"]==[SOURCE_PARENT["commit"]]
           and binding["expected_ci_parents"]==[binding["ci_parent"],binding["target"]["commit"]],
           "Exact predecessor and separately selected verification lineage")
    C.need(type(binding["expected_run_number"]) is int and binding["expected_run_number"]>0
           and type(binding["expected_attempt"]) is int and binding["expected_attempt"]==1
           and binding["workflow_name"]=="Fresh later eight canonical additions",
           "One explicitly selected fresh workflow execution")
    C.need(binding["private_restore"] is False and binding["remote_ref_writes"] is False
           and type(binding["original_Actions_endpoint_requests"]) is int
           and binding["original_Actions_endpoint_requests"]==0
           and binding["whole_repository_native_acceptance"] is None,"No inherited authority or acceptance")
    return binding

def tree_rows(raw):
    C.need(type(raw) is bytes and len(raw)<=16777216,"Finite complete native Git inventory")
    rows={}
    for item in raw.split(b"\0"):
        if not item:continue
        fields,name=item.split(b"\t",1);parts=fields.decode("ascii").split()
        C.need(len(parts)==4 and parts[3].isdigit(),"Typed whole native Git leaf")
        mode,kind,blob,size=parts;name=name.decode("utf-8")
        value={"mode":mode,"type":kind,"git_blob":blob,"bytes":int(size)}
        C.need(path(name) and name not in rows and leaf(value),"Unique ordinary native path")
        rows[name]=value
    return rows

def check_transition(before,after,selection):
    C.need(len(before)==8494 and len(after)==8506,"Complete old/new native input inventories")
    expected=dict(before)
    for operation in selection["operations"]:
        C.need(operation["path"] not in expected,"No existing native file may be overwritten")
        expected[operation["path"]]=operation["after"]
    C.need(after==expected,"All 7780 old source identities and all old native leaves remain literal")
    return {"old_native_inputs":len(before),"new_native_inputs":len(after),
            "additions":12,"modifications":0,"deletions":0,"old_modules":7780}

def check_physical_transition(before,after,selection):
    expected={row["path"]:row["after"] for row in selection["physical_operations"]}
    C.need(type(before) is dict and type(after) is dict and before=={}
           and len(expected)==20 and after==expected,
           "All20 selected physical paths were absent and match their exact ordinary afterimages")
    return {"additions":20,"modifications":0,"deletions":0,
            "native_additions":12,"support_additions":8}

def check_baseline_files(files,before,selection):
    C.need(type(files) is dict and type(before) is dict and len(before)==8494
           and set(before)<=set(files),"Complete retained baseline native-file domain")
    retained={name:files[name] for name in before}
    C.need(C.pin(C.encoded(retained))==BASELINE_INPUT_PIN==selection["baseline_native_inventory"],
           "Every8494 retained baseline mode and complete content identity remains exact")
    return {"files":8494,"modules":7780,"identity":BASELINE_INPUT_PIN}

def check_graph(state,selection):
    rows=validate_selection(selection);graph=state["graph"]
    C.need(set(graph)==set(state["modules_sha256"]) and len(graph)==7788,
           "Complete current canonical import domain")
    for module,deps in graph.items():
        C.need(isinstance(deps,list) and deps==sorted(set(deps))
               and set(deps)<=set(graph),"No missing current canonical supplier")
    new=set(new_modules(selection))
    C.need(all(not(set(deps)&new) for module,deps in graph.items() if module not in new),
           "No old module acquires an added supplier")
    wanted=set(new);pending=list(new)
    while pending:
        for dep in graph[pending.pop()]:
            if dep not in wanted:wanted.add(dep);pending.append(dep)
    C.need(wanted==set(rows),"Exact 21-source transitive dependency closure")
    for module,row in rows.items():
        C.need(state["files"][row["path"]]=={"mode":"100644","identity":row["source"]}
               and graph[module]==sorted(set(row["imports"])-EXTERNALS),"Current selected source and direct imports")
    for row in selection["registry"]:
        C.need(state["files"][row["path"]]=={"mode":"100644","identity":row["identity"]}
               and state["registry"]["projects"][row["project"]]==row["contract"],"Exact current registry contract")
    return {"closure":sorted(wanted),"new":sorted(new),"dependencies":dependency_modules(selection)}

def accept_report(report,state,selection,binding):
    C.need(report["status"]=="passed" and report["mode"]=="changed"
           and report["base"]==binding["baseline"]["commit"] and report["errors"]==[]
           and report["source_commit"]==binding["target"]["commit"]
           and report["toolchain"]==selection["toolchain"],"Complete exact changed-mode verifier result")
    C.need(report["source_modules_sha256"]==state["modules_sha256"]
           and report["source_tree_sha256"]==state["source_tree_sha256"]
           and report["registry_sha256"]==state["registry_sha256"],"Full current source/registry report identity")
    C.need(report["requested_build_modules"]==new_modules(selection)
           and report["requested_audit_projects"]==sorted(r["project"] for r in selection["registry"]),
           "Only the8 additions and all four exact new projects selected")
    C.need(report["verification_script_sha256"]==selection["fixed_native_inputs"]["tools/verify.py"]["sha256"]
           and report["verification_support_sha256"]=={
               n:selection["fixed_native_inputs"]["tools/"+n]["sha256"]
               for n in ("lean_source.py","registry_fragments.py")},"Literal verifier and support controls")
    phases=report["phases"]
    C.need(set(phases)=={"rules","build","kernel_replay","axioms"}
           and all(phases[k]["status"]=="passed" for k in phases),"Every current verifier phase passed")
    C.need(type(phases["build"]["returncode"]) is int and phases["build"]["returncode"]==0
           and type(phases["build"]["selected_module_count"]) is int
           and phases["build"]["selected_module_count"]==8,"Exact selected build result")
    replay=phases["kernel_replay"]
    C.need(all(type(replay[k]) is int for k in ("module_count","batch_size","accepted_unchanged_count",
                                              "requested_replay_count","incomplete_count"))
           and replay["module_count"]==replay["requested_replay_count"]==8
           and replay["batch_size"]==1 and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
           and replay["errors"]==[] and set(replay["accepted_module_keys"])==set(new_modules(selection))
           and all(re.fullmatch("[0-9a-f]{64}",v) for v in replay["accepted_module_keys"].values()),
           "All 8 current objects replayed freshly without inherited keys")
    C.need(type(phases["axioms"]["endpoint_entries_checked"]) is int
           and phases["axioms"]["endpoint_entries_checked"]==330 and phases["axioms"]["errors"]==[],
           "Complete 330-entry registry axiom audit")
    C.need(set(report["endpoint_audits"])=={r["project"] for r in selection["registry"]},"Exact audited projects")
    for row in selection["registry"]:
        audit=report["endpoint_audits"][row["project"]]
        C.need(audit["requested"]==row["contract"]["endpoints"]
               and set(audit["observed_axioms"])==set(audit["requested"])
               and all(isinstance(v,list) and all(isinstance(x,str) for x in v)
                       and set(v)<=C.ALLOWED_AXIOMS for v in audit["observed_axioms"].values()),
               "Exact named public axiom records")
    return replay["accepted_module_keys"]

def accept_calls(compilation,replays,objects,selection,runtime):
    rows=sources(selection)
    C.need(len(compilation)==21 and len({r["metadata"]["compilation_module"] for r in compilation})==21
           and set(objects)==set(replays)==set(rows),"Complete fresh 21-object evidence domain")
    for call in compilation:
        C.successful(call);m=call["metadata"];module=m["compilation_module"]
        C.need(module in rows and m["kind"]=="lean" and m["native"]==runtime["compiler_native"]
               and m["compilation_source_before"]==m["compilation_source_after"]==rows[module]["source"],
               "One successful current-source compiler invocation per closure module")
    for module,calls in replays.items():
        C.need(len(calls)==1,"Exactly one successful official replay per closure module")
        call=calls[0];C.successful(call);m=call["metadata"]
        C.need(m["kind"]=="checker" and m["original_arguments"]==[module]
               and m["native"]==runtime["checker_native"]
               and m["object_before"]==m["object_after"]==objects[module],
               "Fresh official replay of the same retained object and trace")
    return {"fresh_compiled":21,"fresh_official_replays":21,"new_modules":8,
            "existing_dependency_modules":13,"inherited_replay_credit":0}

def type_audit(row):
    names=row["public_declarations"]
    C.need(C.MODULE.fullmatch(row["module"]) and len(names)==len(set(names)),"Exact public type query domain")
    header=("import "+row["module"]+"\nset_option pp.all true\nset_option pp.universes true\n"
            "set_option format.width 1000000\n")
    return (header+"".join("#check @"+name+"\n#print axioms "+name+"\n" for name in names)).encode("utf-8")
