#!/usr/bin/env python3
"""Independent saved-DATA review. No project imports, AST, native or network use."""
import hashlib
import json
import re
import sys
from pathlib import Path

CANDIDATE = "32d3baa6371fac1a63bc927b9b5857ba7a3ad14e"
CANDIDATE_TREE = "d786e9303e38a792bdaacd236d43d5dc98197341"
PACKET_TREE = "63e0a5c2e04864f8fad1427039c1fc406573af4e"
BASELINE = "2f99f2d5389a26610820f7a2e81eee37399c4bb8"
BASELINE_TREE = "3ef5da8bf1619cd6329ec3fc0b2bb31318595101"
PARENT = "e668545fe63340e83dedea218874307f6891f1a0"
ROOT = "research/checkpoints/f86-fourteen-four-zero-output-qualification-native-20261225"
STATUS = "PASS_FOURTEEN_FOUR_ZERO_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE"
ZERO = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion"
FIRST = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture"
FIFTH = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumn"
SCOPE = {"accepted_inputs":54,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
CODE = ["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py",
        "original53/run_gate.py","original53/original51/run_gate.py","original53/original51/original50/run_gate.py"]


def fingerprint(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {"mode":"100644","bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def identity(row):
    return {key:row[key] for key in ("mode","bytes","sha256","git_blob_sha1")}


def safe_read(base, name):
    if not name or name.startswith("/") or any(x in ("", ".", "..") for x in name.split("/")) or name.endswith("TRANSFER_PRIVATE.json"):
        raise ValueError("Unsafe DATA path: " + name)
    path = base / name
    if path.is_symlink() or not path.is_file():
        raise ValueError("Missing regular saved DATA: " + name)
    return path.read_bytes()


def tree_identities(rows):
    dirs = {"": []}
    leaves = {}
    for row in rows:
        name = row["path"]
        if name in leaves:
            raise ValueError("Duplicate tree leaf: " + name)
        leaves[name] = row
        parts = name.split("/")
        for i in range(len(parts)):
            dirs.setdefault("/".join(parts[:i]), [])
        parent, _, leaf = name.rpartition("/")
        dirs[parent].append((leaf, row["mode"], row["git_blob_sha1"], False))
    result = {}
    for directory in sorted(dirs, key=lambda d:(d.count("/") + bool(d), d), reverse=True):
        entries = dirs[directory]
        data = b"".join(mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(sha)
                        for name, mode, sha, sub in sorted(entries, key=lambda r:(r[0]+("/" if r[3] else "")).encode()))
        sha = hashlib.sha1(b"tree " + str(len(data)).encode() + b"\0" + data).hexdigest()
        result[directory] = sha
        if directory:
            parent, _, name = directory.rpartition("/")
            dirs[parent].append((name, "40000", sha, True))
    return result


def verify(packet, evidence):
    checks = []
    def ck(name, ok, detail=None):
        row = {"id":name,"ok":bool(ok)}
        if detail is not None:
            row["evidence"] = detail
        checks.append(row)
    def EJ(name):
        return json.loads(safe_read(evidence, name))
    recipe = json.loads(safe_read(packet, "ZERO_OUTPUT_DATA_INPUT_RECIPE.json"))
    whole = {name:safe_read(packet,name) for name in recipe["files"]}
    def text(name):
        return whole[name].decode("utf-8")
    def J(name):
        return json.loads(whole[name])
    def fp(name):
        return fingerprint(whole[name])
    pins = J("gate_pins.json")
    req = J("CONTROL_REVIEW_REQUIREMENTS.json")
    binding = J("BODY_BINDINGS.json")
    records = list(binding["rows"]) + [{"path":n,**fp(n)} for n in binding["excluded_paths"]]
    records.sort(key=lambda r:r["path"])
    rows = {r["path"]:r for r in records}
    git = EJ("ACTUAL_CURRENT_GIT.json")
    prior = EJ("BASELINE_AND_SOURCE_AUTHORITIES.json")
    spine = EJ("ACTUAL_OUTSIDE_PACKET_GIT.json")
    current_tree = git["packet_tree"]
    actual = {r["path"]:r for r in current_tree["tree"] if r["type"] == "blob"}
    git_dirs = {r["path"]:r for r in current_tree["tree"] if r["type"] == "tree"}
    ck("git/candidate",git["candidate_commit"]["sha"] == CANDIDATE)
    ck("git/sole_parent",[r["sha"] for r in git["candidate_commit"]["parents"]] == [PARENT])
    ck("git/whole_tree",git["candidate_commit"]["tree"]["sha"] == CANDIDATE_TREE)
    ck("git/packet",current_tree["sha"] == PACKET_TREE and current_tree["truncated"] is False)
    ck("git/exact_counts",len(actual)==len(rows)==3092 and len(git_dirs)==641)
    ck("git/no_extra_entry_kind",len(actual)+len(git_dirs)==len(current_tree["tree"]))
    ck("git/exact_path_domain",set(actual)==set(rows))
    ck("git/all_record_paths_unique",len(rows)==len(records))
    ck("maps/equal",binding==J("SOURCE_MANIFEST.json"))
    ck("maps/exclude_exactly_four",binding["excluded_paths"] == ["BODY_BINDINGS.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json","gate_pins.json"])
    ck("maps/strict_counts",req["current_file_count"]==binding["current_file_count"]==3092 and req["pin_count"]==len(pins["files"])==3091 and req["immutable_approval_count"]==3090)
    ck("maps/pin_domain",set(pins["files"])==set(rows)-{"gate_pins.json"})
    for name,row in rows.items():
        found=actual.get(name,{})
        ck("current/actual_identity/"+name,found.get("mode")==row["mode"]=="100644" and found.get("size")==row["bytes"] and found.get("sha")==row["git_blob_sha1"])
        ck("current/safe_identity/"+name,not name.startswith("/") and all(x not in ("", ".", "..") for x in name.split("/")) and type(row["bytes"]) is int and row["bytes"]>=0 and re.fullmatch("[0-9a-f]{64}",row["sha256"]) is not None)
        if name != "gate_pins.json":
            ck("current/pin/"+name,pins["files"].get(name)==row["sha256"])
    recomputed=tree_identities(records)
    ck("git/recomputed_packet",recomputed[""]==PACKET_TREE)
    ck("git/recomputed_tree_domain",set(recomputed)-{""}==set(git_dirs))
    for name,entry in git_dirs.items():
        ck("git/subtree/"+name,entry["sha"]==recomputed[name] and entry["mode"]=="040000")
    ck("whole/recipe_unique",len(whole)==len(recipe["files"])==147)
    ck("whole/recipe_order",list(whole)==recipe["files"] and list(whole)[0]=="gate_pins.json")
    for name,raw in whole.items():
        ck("whole/exact/"+name,fp(name)==identity(rows[name]))
    ck("whole/no_binary_claim",not any(n.endswith(".olean") for n in whole))
    branch_name=ROOT.rsplit("/",1)[1]
    for level,child in (("root","research"),("research","checkpoints"),("checkpoints",branch_name)):
        a=spine["trees"]["current_"+level]["tree"];b=spine["trees"]["parent_"+level]["tree"]
        outside=lambda xs:[{k:r[k] for k in ("path","mode","type","sha")} for r in xs if r["path"]!=child]
        ck("git/outside_packet/"+level,outside(a)==outside(b))
    top=spine["trees"]["current_root"]
    ck("git/spine_root_link",top["sha"]==CANDIDATE_TREE)
    for side in ("current","parent"):
        for upper,lower in (("root","research"),("research","checkpoints")):
            row=next(r for r in spine["trees"][side+"_"+upper]["tree"] if r["path"]==lower)
            ck("git/spine_join/"+side+"/"+lower,row["type"]=="tree" and row["sha"]==spine["trees"][side+"_"+lower]["sha"])
    cp=spine["trees"]["current_checkpoints"]["tree"];bp=spine["trees"]["parent_checkpoints"]["tree"]
    ck("git/only_new_packet",next(r for r in cp if r["path"]==branch_name)["sha"]==PACKET_TREE and not any(r["path"]==branch_name for r in bp))
    ck("git/exact3092_additions",len(cp)==len(bp)+1 and len(actual)==3092)
    oldpins=J("prior_paired54/gate_pins.json")
    oldreview=J("prior_paired54/INDEPENDENT_CONTROL_REVIEW.json")
    oldtree=prior["baseline_packet"]
    oldactual={r["path"]:r for r in oldtree["tree"] if r["type"]=="blob"}
    history=J("ZERO_OUTPUT_BASELINE_PRESERVATION.json")
    oldrows={r["path"]:r for r in history["rows"]}
    ck("baseline/actual_commit",prior["baseline_commit"]["sha"]==BASELINE==history["baseline_commit"])
    ck("baseline/actual_packet",oldtree["sha"]==BASELINE_TREE==history["baseline_packet_tree"] and oldtree["truncated"] is False)
    ck("baseline/all2975",len(oldactual)==len(oldrows)==history["baseline_file_count"]==2975 and set(oldactual)==set(oldrows)==set(oldpins["files"])|{"gate_pins.json"})
    for name,row in oldrows.items():
        original=oldactual[name];at=row["retained_at"]
        ck("baseline/actual_identity/"+name,original["sha"]==row["git_blob_sha1"] and original["size"]==row["bytes"] and original["mode"]==row["mode"]=="100644")
        ck("baseline/current_preservation/"+name,at in rows and identity(rows[at])==identity(row))
        expected=fp("prior_paired54/gate_pins.json")["sha256"] if name=="gate_pins.json" else oldpins["files"][name]
        ck("baseline/original_pin/"+name,row["sha256"]==expected==pins["files"].get(at))
    aliases=sorted(n for n,r in oldrows.items() if r["retained_at"]!=n)
    ck("baseline/exact17_archives",aliases==history["overwritten_paths"] and len(aliases)==17)
    ck("baseline/coverage_qualification",history["whole_local_baseline_bodies"]==429 and history["actual_Git_identity_and_prior_approval_reuses"]==2546)
    ck("baseline/genuine_review_identity",fp("prior_paired54/INDEPENDENT_CONTROL_REVIEW.json")["sha256"]=="bdafa9b6a029e3c4aa857f9fdb9b1bf81423c4b2e8c854736a41b67b89de6c3a")
    ck("baseline/active_pins_identity",fp("prior_paired54/gate_pins.json")["sha256"]=="6a2bb03bb09213e7837ba47128aef0373a24be0e904a6b5226e443443b378119")
    ck("baseline/genuine_scope",oldreview["approved_scope"]==oldpins["new_scope"]=={"accepted_inputs":54,"new_modules":2,"new_endpoints":2,"native_stages":6} and oldpins["enabled"] is True)
    ck("baseline/genuine_code_scope",oldreview["approved_code_sha256"]=={n:oldpins["files"][n] for n in CODE})
    ck("baseline/genuine_immutable_map",oldreview["approved_immutable_input_sha256"]=={n:h for n,h in oldpins["files"].items() if n!="INDEPENDENT_CONTROL_REVIEW.json"})
    ck("current/disabled",pins["enabled"] is False and len(pins["activation_blockers"])==2)
    ck("current/placeholder",J("INDEPENDENT_CONTROL_REVIEW.json")["approved"] is False and J("INDEPENDENT_CONTROL_REVIEW.json")["status"]=="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW")
    ck("current/exact_scope",pins["new_scope"]==req["approved_scope"]==J("ENDPOINTS.json")["scope"]==SCOPE)
    ck("current/exact_limits",pins["limits"]==req["limits"]==oldpins["limits"]==LIMITS)
    ck("current/exact_code_set",req["code_files"]==CODE and req["approved_code_sha256"]=={n:fp(n)["sha256"] for n in CODE})
    ck("current/strict_descriptor",set(pins["control_review"])=={"file","sha256"} and pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":fp("INDEPENDENT_CONTROL_REVIEW.json")["sha256"]})
    ck("current/required_status",req["required_status"]==STATUS==J("FINALIZATION_CONTRACT.json")["required_status"])
    for name in CODE[1:]:
        ck("current/unchanged_executable/"+name,fp(name)["sha256"]==oldpins["files"][name])
    ck("runtime/unchanged_descriptor",pins["runtime"]==oldpins["runtime"])
    ck("runtime/exact_manifest",fp("runtime_manifest.json")["sha256"]=="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"==oldpins["files"]["runtime_manifest.json"])
    ck("runtime/5151",pins["runtime"]["actual_runtime_entry_count"]==5151 and pins["runtime"]["inventory_entry_count"]==5145 and pins["runtime"]["hydrator_parent_count"]==6)
    ck("runtime/pinned419",pins["toolchain"]==oldpins["toolchain"]=="leanprover/lean4:v4.19.0")
    claim_record=J("ACTUAL_NATIVE_CLAIM.json");claim=claim_record["task"]
    expected_claim={"taskId":"p196-r64-zero-exclusion-output-native-54-1-1","agentNumber":64,"owner":"bowen","fence":1,"expiresAt":1798339683668,"status":"active","resultEventId":None,"updatedAt":1798338783668}
    final=J("FINALIZATION_CONTRACT.json")
    ck("authority/exact_original_issuance",claim==expected_claim==req["current_claim"]==final["current_claim_snapshot"])
    ck("authority/strict_fence",pins["native_task_fence"]==claim["fence"]==1)
    ck("authority/issuance_not_live",claim_record["snapshot_is_historical_issuance_not_live_lookup"] is True and claim_record["root_checks_live_ownership_before_activation"] is True and final["snapshot_is_not_a_live_lease_claim"] is True)
    ck("authority/recovery_requires_amendment",final["claim_recovery_requires_explicit_current_authority_amendment"] is True)
    ck("authority/root_exclusive",final["root_only_dispatch_and_intake"] is True and final["root_final_authentication_required"] is True)
    ck("authority/independent_roles",final["current_control_author"]=="Audit" and final["current_control_reviewer"]=="Uniform" and final["current_source_author"]=="Root" and final["current_source_reviewer"]=="Audit")
    ck("authority/fresh_route",pins["proposed_branch"]=="research/f86-fourteen-four-zero-output-qualification-native-20261225" and pins["proposed_workflow"]==".github/workflows/research-f86-fourteen-four-zero-output-qualification-native-20261225.yml")
    ck("finalization/immutable_exclusion",final["approved_immutable_map_excludes_only"]==req["immutable_approval_excludes_only"]=="INDEPENDENT_CONTROL_REVIEW.json")
    ck("finalization/descriptor_keys",final["descriptor_keys"]==req["descriptor_exact_keys"]==["file","sha256"])
    ck("finalization/no_local_execution_claim",final["optional_local_project_preflight_executed"] is False and final["no_proof_acceptance_from_data_checks"] is True and final["future_preflight_required"] is True)
    ck("finalization/exact_three_allowed_steps",len(final["permitted_finalization"])==3 and "Replace only INDEPENDENT_CONTROL_REVIEW.json" in final["permitted_finalization"][0] and "same-owned current fence" in final["permitted_finalization"][1] and "Root alone" in final["permitted_finalization"][2])
    ck("finalization/author_maps_qualified","author-candidate snapshots" in final["author_maps_after_finalization"] and "Operative gate_pins.files" in final["author_maps_after_finalization"])
    grafts=J("ZERO_OUTPUT_CURRENT_GRAFTS.json")["groups"]
    sourcebindings=J("SOURCE_CURRENT_BINDINGS.json")
    ck("graft/exact_four_groups",sourcebindings["groups"]==grafts and [(g["prefix"],len(g["files"])) for g in grafts]==[("current_zero_source",12),("current_zero_review",31),("current_zero_root_authentication",4),("failed_paired54",32)])
    for group in grafts:
        prefix=group["prefix"]
        ck("graft/tree/"+prefix,tree_identities(group["files"])[""]==group["packet_tree"]==recomputed[prefix])
        ck("graft/domain/"+prefix,{n[len(prefix)+1:] for n in rows if n.startswith(prefix+"/")}=={r["path"] for r in group["files"]})
        for item in group["files"]:
            name=prefix+"/"+item["path"]
            ck("graft/identity/"+name,item["current_path"]==name and identity(item)==identity(rows[name]))
            if not name.endswith(".olean"):
                ck("graft/complete_text/"+name,name in whole and fp(name)==identity(item))
    ck("graft/no_target_native_admission",sourcebindings["target_native_acceptance"] is None and sourcebindings["old_source_freeze_labels_unchanged"] is True)
    targets=pins["targets"]
    ck("source/one_exact_target",len(targets)==1 and targets[0]["module"]==ZERO and targets==J("SELECTED_TARGETS.json"))
    target=targets[0];authority=pins["source_authorities"][ZERO]
    review=J(authority["file"]);auth=J(authority["root_authentication_file"])
    contract=J("contracts/zero_exclusion.json")
    ck("source/all_authority_maps",pins["source_authorities"]==sourcebindings["authorities"]==req["source_authorities"]=={ZERO:J("ZERO_OUTPUT_SOURCE_AUTHORITY.json")["target"]})
    ck("source/genuine_full_remote_review",text(authority["file"])==prior["genuine_source_review"]["body"] and fp(authority["file"])==prior["genuine_source_review"]["fingerprint"])
    ck("source/genuine_full_remote_root_auth",text(authority["root_authentication_file"])==prior["root_source_authentication"]["body"] and fp(authority["root_authentication_file"])==prior["root_source_authentication"]["fingerprint"])
    ck("source/genuine_review_identity",fp(authority["file"])["sha256"]==authority["sha256"]=="7a342bfd4e73d276325ed4bf30623ac7e69fe851e21fe2c278ce6d5cfa8fe9a8" and authority["review_commit"]=="2f4e8fd40dfe6ec851fd244765ded8f632f932d3")
    ck("source/current_candidate",review["candidate"]["commit"]==authority["candidate_commit"]=="a588857fd8c190dd5f9464e3db756a6b802d714b")
    ck("source/review_schema",review["schema"]==1 and review["status"]=="PASS_UNCOMPILED" and review["exact_source_scope"]=={"new_modules":1,"endpoints":1})
    ck("source/actual_static_schema",review["static_verification"]==authority["static_verification"] and review["static_verification"]["check_count"]==500 and review["static_verification"]["failed"]==0)
    ck("source/review_no_execution",review["native_acceptance"] is False and review["control_approval"] is False)
    for kind in ("source","audit"):
        actual_pin=fp(target[kind+"_file"])
        ck("source/complete_"+kind,actual_pin["sha256"]==target[kind+"_sha256"]==review[kind]["sha256"] and actual_pin["bytes"]==target[kind+"_bytes"])
        ck("source/imports_"+kind,re.findall(r"^import\s+(\S+)\s*$",text(target[kind+"_file"]),re.M)==target[kind+"_imports"])
    ck("source/exact_repair_pin",target["source_bytes"]==63833 and target["source_sha256"]=="595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158")
    ck("source/exact_audit_pin",target["audit_bytes"]==8429 and target["audit_sha256"]=="f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a")
    source=text(target["source_file"]);audit=text(target["audit_file"]);short=target["endpoints"][0].rsplit(".",1)[1]
    source_type=source.split("theorem "+short,1)[1].split(" := by",1)[0]
    audit_type=audit.split("\nexample",1)[1].split(" :=",1)[0]
    telescope=contract["public_telescope"]
    ck("type/unique_source_theorem",source.count("theorem "+short)==1 and len(target["endpoints"])==1)
    ck("type/unique_full_literal_audit",audit.count("\nexample\n")==1)
    ck("type/exact_source",source_type==contract["literal_type"]==review["complete_source_type"]==review["full_type"]==auth["complete_source_type"])
    ck("type/exact_literal_audit",audit_type==contract["audit_literal_type"]==review["complete_literal_audit_type"]==review["full_literal_type"]==auth["complete_literal_audit_type"])
    ck("type/exact_telescope",telescope==review["public_telescope"]==auth["public_telescope"] and source_type.startswith(telescope) and audit_type.startswith(telescope))
    ck("type/17_binders",len(re.findall(r"\([A-Za-z][A-Za-z0-9_]* :",telescope))==17==contract["original_binders"]==review["original_binders"])
    ck("type/14_premises",len(re.findall(r"\(h[A-Za-z0-9_]* :",telescope))==14==contract["original_premises"]==review["original_premises"])
    ck("type/five_implications",contract["conclusion_implications"]==review["conclusion_implications"]==5)
    ck("type/no_new_premises",contract["additional_public_premises"]==review["new_public_premises"]==auth["new_public_premises"]==0 and type(auth["additional_public_premises"]) is list and auth["additional_public_premises"]==[])
    ck("type/entire_previous_conclusion",contract["entire_prior_conclusion_retained"] is True and review["retained_entire_prior_conclusion"] is True)
    ck("type/retained_literal12",len(contract["literal_support"])==12)
    ck("type/initial_newline",source_type.startswith("\n") and audit_type.startswith("\n"))
    ck("type/exact_prints",re.findall(r"^#print axioms\s+(\S+)\s*$",source,re.M)==[short] and re.findall(r"^#print axioms\s+(\S+)\s*$",audit,re.M)==target["endpoints"])
    ck("type/exact_contract_endpoint",J("ENDPOINTS.json")["endpoints"]==[contract] and contract["module"]==ZERO and contract["endpoint"]==target["endpoints"][0])
    operation=J("current_zero_source/REPAIR_OPERATIONS.json")
    expected_operation={"kind":"identifier_qualification","declaration":"growth_identity","old":"      output q i + q (i-1) + carry q (N-i) := by","replacement":"      DecimalDigits.output q i + q (i-1) + carry q (N-i) := by","proof_body_changed":False,"private_statement_header_changed":True}
    ck("repair/exact_single_operation",operation==[expected_operation])
    oldsource=text("current_zero_source/original/Source.lean.txt")
    ck("repair/whole_inverse",source.count(expected_operation["replacement"])==1 and source.replace(expected_operation["replacement"],expected_operation["old"])==oldsource)
    ck("repair/whole_forward",oldsource.count(expected_operation["old"])==1 and oldsource.replace(expected_operation["old"],expected_operation["replacement"])==source)
    ck("repair/old_source_preserved",oldsource==text("source_zero_exclusion/current/OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean"))
    ck("repair/audit_whole_preserved",audit==text("current_zero_source/original/Audit.lean.txt")==text("source_zero_exclusion/current/AUDIT_OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean"))
    ck("repair/public_suffix_unchanged",source[source.index("theorem "+short):]==oldsource[oldsource.index("theorem "+short):])
    ck("root/actual_schema",auth["source"]["commit"]==authority["candidate_commit"] and auth["genuine_source_review"]["commit"]==authority["review_commit"] and auth["genuine_source_review"]["sha256"]==authority["sha256"])
    ck("root/actual_binding_schema",auth["source_binding"]==review["source"] and auth["audit_binding"]==review["audit"])
    ck("root/whole_identity",fp(authority["root_authentication_file"])==authority["root_authentication_identity"] and authority["root_authentication_commit"]==PARENT)
    ck("root/status",auth["status"]==authority["root_authentication_status"]=="PASS_ROOT_GENUINE_ZERO_EXCLUSION_OUTPUT_REPAIR_SOURCE_AUTHENTICATION")
    reproduced=auth["root_actual_reproduction"]
    ck("root/500_100_31",(reproduced["independent_records"],reproduced["author_records"],reproduced["schema_checks"],reproduced["failed"])==(500,100,31,0) and reproduced["byte_exact_to_saved_genuine_report"] is True)
    ck("root/full_report",reproduced["complete_output"]["sha256"]==review["static_verification"]["report_pin"]["sha256"]=="73fdd86a0b9846dbcb1ec55a05662ce6f577b61386953b1fdf50f411bfa291a3")
    ck("root/source_only",auth["source_only_uncompiled"] is True and auth["native_acceptance"] is False and auth["control_approval"] is False)
    accepted=J("accepted_imports.json");imports=accepted["imports"]
    graph={r["module"]:r["imports"] for r in imports}
    closure=J("EXACT_SOURCE_CLOSURE.json")
    ck("imports/whole54_manifest_unchanged",fp("accepted_imports.json")["sha256"]==oldpins["files"]["accepted_imports.json"]=="bd3b6119000985a5b73c73321da5ca57c6a88d5a68502d7996e8edeff3e98619")
    ck("imports/exact54",len(imports)==len(graph)==54 and pins["closure"]==oldpins["closure"]=={"file":"accepted_imports.json","sha256":fp("accepted_imports.json")["sha256"],"expected_import_count":54})
    ck("imports/first_and_fifth_absent",FIRST not in graph and FIFTH not in graph and ZERO not in graph)
    ck("imports/old_proofs_not_repeated",accepted["old_source_compilations"]==accepted["old_replays"]==accepted["canonical_key_updates"]==0)
    for row in imports:
        ck("imports/exact_prior_row/"+row["module"],row in J("failed_paired54/selected_originals/r64-fourteen-first-departure-output-qualification-bootstrap/accepted_imports.json")["imports"])
        ck("imports/provider_identity/"+row["module"],all(isinstance(row[k],dict) and "sha256" in row[k] and re.fullmatch("[0-9a-f]{64}",row[k]["sha256"]) for k in ("source","object")))
    ck("closure/accepted_graph",closure["accepted_graph"]==graph)
    ck("closure/target_graph",closure["target_graph"]=={ZERO:target["source_imports"]} and closure["graph"]=={**graph,ZERO:target["source_imports"]}==J("current_zero_review/EXACT_CURRENT_CLOSURE.json")["graph"])
    cg=closure["graph"]
    ck("closure/55_91_5",(len(cg),sum(d.startswith("P196.") for ds in cg.values() for d in ds),sum(d=="Std" for ds in cg.values() for d in ds))==(55,91,5))
    ck("closure/54_0_1_1_3",(closure["accepted_inputs"],closure["pending_inputs"],closure["pending_admission_inputs"],closure["new_modules"],closure["endpoints"],closure["native_stages"])==(54,0,0,1,1,3))
    current_scope={"accepted_inputs":54,"pending_inputs":0,"new_modules":1,"endpoints":1,"total_nodes":55,"project_edges":91,"standard_edges":5,"prospective_native_stages":3}
    ck("closure/current_review_scope",review["scope"]==auth["current_scope"]==current_scope)
    ck("closure/no_current_acceptance",closure["native_acceptance"] is None and closure["new_object"] is None and closure["FirstDeparture_dependency"] is False and closure["FirstDeparture_target"] is False and closure["Fifth_dependency"] is False and closure["distinct_ThreeZeroCut54_cone"] is True)
    active=set();reached=set();bad=[]
    def visit(name):
        if name=="Std":return
        if name in active or name not in cg:
            bad.append(name);return
        if name in reached:return
        active.add(name)
        for dep in cg[name]:visit(dep)
        active.remove(name);reached.add(name)
    visit(ZERO)
    ck("closure/all54_reachable_no_cycle",not bad and reached==set(cg))
    historical=J("source_zero_exclusion/base/EXACT_SOURCE_CLOSURE.json")
    ck("closure/historical_pending_unchanged",historical==J("source_zero_exclusion/current/INHERITED_SOURCE_CLOSURE.json") and historical["accepted_inputs"]==51 and historical["pending_inputs"]==3 and historical["graph"]==cg)
    ck("closure/later_admissions_separate",{**historical["accepted_graph"],**historical["pending_graph"]}==graph and J("DEPENDENCY_ADMISSION_RESOLUTION.json")["historical_source_closures"]=={"zero_exclusion":historical})
    admission=J("admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json")
    fif=next(r for r in imports if r["module"]==target["source_imports"][0])
    admitted=admission["targets"][0];original=fif["original_acceptance"]
    ck("admission/Fifteenth_genuine",fp("admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json")["sha256"]=="195118c7514caff5d1f03b89ee585fa4b61afae9c5091feb02c432810f42300c" and original["commit"]=="1977277128bb8d9d11e9682f1daced59f68da2ab" and admission["status"]=="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION")
    ck("admission/scoped53_to54",admission["accepted_modules"]==admission["accepted_endpoints"]==1 and admission["accepted_inputs_before"]==53 and admission["branch_closure_count_after"]==54 and admitted["module"]==fif["module"])
    ck("admission/source_object_providers",admitted["source"]==fif["source"] and admitted["object"]==fif["object"] and admitted["audit"]==original["audit"])
    ck("admission/exact_saved_object",fif["object"]["bytes"]==2092800 and fif["object"]["sha256"]=="aa6c91bda0a71e4c3d84cb0a398277cad3d229bd903ebbe08a9e1bdf01625558" and fif["object"]["commit"]=="5482d2455fd98e4dbd9f5b659ed499ec297c2883")
    ck("admission/full_modes_preserved",all(p["original_zip_mode"]==33188 and p["original_permission_mode"]==420 and p["mode"]=="100644" for p in (fif["source"],fif["object"],original["audit"])))
    ck("admission/full_statement",original["full_public_type"]==admitted["complete_source_type"] and original["full_audit_type"]==admitted["complete_literal_audit_type"] and original["public_telescope"]==admitted["public_telescope"])
    ck("admission/17_14_5",(admitted["original_binders"],admitted["original_premises"],admitted["conclusion_implications"],admitted["additional_public_premises"])==(17,14,5,0))
    ck("admission/three_prior_stages",[(r["stage"],r["returncode"]) for r in original["stages"]]==[("compile",0),("official_replay",0),("imported_audit",0)] and original["stages"]==admitted["stages"])
    ck("admission/standard_axioms",all(a==["propext","Classical.choice","Quot.sound"] for a in admitted["endpoint_axioms"].values()) and len(admitted["endpoint_axioms"])==1)
    ck("admission/unknowns_preserved",admission["original_compiler_binary_sha256"] is None and admission["original_full_std_inventory"] is None and admitted["trace_sha256"] is None and admitted["canonical_replay_key"] is None)
    failed_prefix="failed_paired54/selected_originals/r64-fourteen-first-departure-output-qualification-native/"
    failed_run=J(failed_prefix+"evidence/run.json")
    custody=J("failed_paired54/ORIGINAL_SELECTED_CUSTODY.json")
    slots=J("failed_paired54/ORIGINAL_REQUEST_SLOTS.json")
    failed_log=text(failed_prefix+"evidence/"+ZERO.rsplit(".",1)[1]+".compile.log")
    ck("failure/exact_original_identity",custody["original"]["head"]==BASELINE and (custody["original"]["run"],custody["original"]["job"],custody["original"]["attempt"])==(52040519477,160907910093,1))
    ck("failure/exact_original_run",failed_run["source_commit"]==BASELINE and failed_run["status"]=="failed" and failed_run["pins_sha256"]==fp("prior_paired54/gate_pins.json")["sha256"])
    ck("failure/four_actual_stages",[(r["module"],r["stage"],r["returncode"]) for r in failed_run["stages"]]==[(FIRST,"compile",0),(FIRST,"official_replay",0),(FIRST,"imported_audit",0),(ZERO,"compile",1)])
    ck("failure/four_actual_starts",failed_run["native_launch_attempts"]==failed_run["native_processes_started"]==4)
    ck("failure/no_zero_object_or_later_stage",custody["failed_second_object_present"] is False and len(failed_run["targets"])==1 and failed_run["targets"][0]["module"]==FIRST and not any(n.startswith(failed_prefix+"objects/") and n.endswith(ZERO.rsplit(".",1)[1]+".olean") for n in rows))
    ck("failure/failed_source_exact",text(failed_prefix+"lean/"+ZERO.replace(".","/")+".lean")==oldsource and text(failed_prefix+"lean/Audits/"+ZERO.rsplit(".",1)[1]+".lean")==audit)
    ck("failure/log_preserved_exact",failed_log==text("current_zero_source/original/compile.log"))
    ck("failure/concrete_output_collision","error: application type mismatch\n  output q" in failed_log and "Agent9.InverseFibers.State" in failed_log and "DecimalDigits.output q i" in failed_log and "unknown identifier 'growth_identity'" in failed_log)
    ck("failure/recovered_sorry_is_rejected","sorryAx" in failed_log and failed_run["stages"][-1]["returncode"]==1 and custody["native_acceptance"] is False)
    ck("failure/54_inputs_unchanged",failed_run["failure_postcheck"]["status"]=="passed" and failed_run["failure_postcheck"]["accepted_import_count"]==54 and failed_run["failure_postcheck"]["failures"]==[])
    ck("failure/5151_runtime_unchanged",failed_run["failure_runtime_postcheck"]["status"]=="passed" and failed_run["failure_runtime_postcheck"]["actual_entries"]==5151 and failed_run["failure_runtime_postcheck"]["actual_records_sha256"]=="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229")
    ck("failure/same54_manifest",whole["accepted_imports.json"]==whole["failed_paired54/selected_originals/r64-fourteen-first-departure-output-qualification-bootstrap/accepted_imports.json"])
    ck("failure/LOG1_spent_body_missing",slots["LOG"]["attempts"]==1 and slots["LOG"]["status"]=="CLOSED_NONSTRING_TOOL_RESPONSE_NO_LOG_BODY_RETAINED")
    ck("failure/ART1_closed",slots["ART"]["attempts"]==1 and slots["ART"]["status"]=="COMPLETE_CLOSED_WHOLE_OUTER_INNER_AND3095_MEMBERS_VERIFIED" and slots["ART"]["artifact_id"]==17948104195)
    for saved in custody["selected"]:
        name="failed_paired54/selected_originals/"+saved["path"]
        ck("failure/selected_identity/"+saved["path"],name in rows and all(rows[name][k]==saved[k] for k in ("bytes","sha256","git_blob_sha1")) and rows[name]["mode"]==saved["repository_mode"])
    historical_object=custody["successful_first_object"]
    ck("failure/historical_first_object_only",historical_object["sha256"]==failed_run["targets"][0]["object_sha256"] and FIRST not in graph and FIRST not in [t["module"] for t in targets])
    code=text("run_gate.py");workflow=text("WORKFLOW.yml");oldcode=text("prior_paired54/run_gate.py")
    for name,delta_name,count in (("run_gate.py","ZERO_OUTPUT_CONTROLLER_DELTA.json",9),("WORKFLOW.yml","ZERO_OUTPUT_WORKFLOW_DELTA.json",5)):
        delta=J(delta_name);old=text("prior_paired54/"+name);current=text(name)
        ck("inverse/metadata/"+name,delta["baseline_commit"]==BASELINE and delta["baseline_file"]=="prior_paired54/"+name and delta["current_file"]==name and len(delta["groups"])==count)
        ck("inverse/whole_pins/"+name,fingerprint(old)==delta["before"] and fingerprint(current)==delta["after"])
        forward=old
        for i,group in enumerate(delta["groups"]):
            ck("inverse/forward_occurrence/"+name+"/"+str(i),forward.count(group["before"])==group["occurrences"])
            forward=forward.replace(group["before"],group["after"])
        ck("inverse/whole_forward/"+name,forward==current)
        reverse=current
        for i,group in reversed(list(enumerate(delta["groups"]))):
            ck("inverse/reverse_occurrence/"+name+"/"+str(i),reverse.count(group["after"])==group["occurrences"])
            reverse=reverse.replace(group["after"],group["before"])
        ck("inverse/whole_reverse/"+name,reverse==old)
    config=J("ZERO_OUTPUT_CONFIG_DELTA.json")
    oldconfig={k:v for k,v in oldpins.items() if k!="files"};newconfig={k:v for k,v in pins.items() if k!="files"}
    changed={k for k in set(oldconfig)|set(newconfig) if (k in oldconfig)!=(k in newconfig) or oldconfig.get(k)!=newconfig.get(k)}
    ck("inverse/config_exact_ten_keys",changed=={g["key"] for g in config["groups"]} and len(config["groups"])==10)
    forward=dict(oldconfig);reverse=dict(newconfig)
    for group in config["groups"]:
        key=group["key"]
        ck("inverse/config_value/"+key,(key in oldconfig)==group["had_before"] and (key in newconfig)==group["had_after"] and oldconfig.get(key)==group["before"] and newconfig.get(key)==group["after"])
        if group["had_after"]:forward[key]=group["after"]
        else:forward.pop(key,None)
    for group in reversed(config["groups"]):
        if group["had_before"]:reverse[group["key"]]=group["before"]
        else:reverse.pop(group["key"],None)
    ck("inverse/config_whole_both_directions",forward==newconfig and reverse==oldconfig)
    def span(body,start,end):
        return body[body.index(start):body.index(end)]
    native=span(code,"        def stage(",'        need(len(record["targets"])')
    native_old=span(oldcode,"        def stage(",'        need(len(record["targets"])')
    ck("native/exact3921",native==native_old and fingerprint(native)["bytes"]==3921 and fingerprint(native)["sha256"]=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4")
    for label,start,end in (("restore_bind","def bind_restored(","def main():"),("restore_main","def main():","        def stage("),("old53_authority","def validate_reviewed_original53(","def validate_original_authority(")):
        ck("native/whole_unchanged/"+label,span(code,start,end)==span(oldcode,start,end))
    ck("native/restoration6950",fingerprint(span(code,"def main():","        def stage("))["bytes"]==6950)
    values={"SCHEMA":pins["schema"],"TASK":claim["taskId"],"BRANCH":pins["proposed_branch"],"SCOPE":SCOPE,
        "CODE":tuple(CODE),"EXACT_TARGETS":[[ZERO,target["source_sha256"],target["audit_sha256"]]],
        "EXACT_ENDPOINTS":{ZERO:target["endpoints"][0]},"EXACT_TARGET_IMPORTS":{ZERO:target["source_imports"]},
        "EXACT_SOURCE_AUTHORITIES":pins["source_authorities"],"EXACT_CONTRACTS":{ZERO:"contracts/zero_exclusion.json"},
        "EXACT_GRAPH_COUNTS":{"total_nodes":55,"project_edges":91,"standard_edges":5},
        "EXACT_SOURCE_GROUPS":[(g["prefix"],g["packet_tree"],len(g["files"])) for g in grafts]}
    for name,value in values.items():
        ck("controller/exact_constant/"+name,code.count(name+" = "+repr(value)+"\n")==1)
    guards=[
        ('full_immutable','review.get("approved_immutable_input_sha256") == immutable'),
        ('seven_codes','review.get("approved_code_sha256") == {n:files[n] for n in CODE}'),
        ('strict_fence','and claim["fence"] == 1'),
        ('full17_14','(source_review["original_binders"],source_review["original_premises"],\n                  source_review["conclusion_implications"]) == (17,14,5)'),
        ('actual_root_source','auth["source"]["commit"]'),
        ('actual_root_review','auth["genuine_source_review"]["commit"]'),
        ('actual_source_identity','auth["source_binding"] == source_review["source"]'),
        ('empty_additional_list','auth["additional_public_premises"] == []'),
        ('root_not_controls','auth["control_approval"] is False'),
        ('source_not_native','source_review["native_acceptance"] is False'),
        ('exact_three_launches','record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3'),
        ('exact_one_object','and len(objects) == 1'),
        ('no_existing_object','need(not obj.exists() and not obj.is_symlink()'),
        ('same_object_replay','need(digest(obj) == same_hash, "Same-object replay identity changed")'),
        ('same_object_audit','need(digest(obj) == same_hash, "Same-object imported audit identity changed")'),
        ('first_failure_stop','raise RuntimeError("Actual stage failure: " + label)'),
        ('root_route','"refs/heads/"+BRANCH'),
        ('one_endpoint_audit','need(len(axioms) == 1, "Exact one-endpoint target audit differs")')]
    for name,fragment in guards:ck("controller/guard/"+name,fragment in code)
    ck("controller/strict_current_status",STATUS in code)
    ck("controller/exact_stage_order",native.index('stage(target, "compile"')<native.index('stage(target, "official_replay"')<native.index('stage(target, "imported_audit"'))
    ck("controller/exact_Lean_flags",'flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]' in native)
    ck("controller/no_old_proof_claim",'old_source_compilations=0, old_replays=0' in code or '"old_source_compilations": 0, "old_replays": 0' in code)
    ck("controller/restore_before_native",code.index("snapshot = restore.restore_accepted_imports(")<code.index("        def stage("))
    ck("controller/runtime_before_native",code.index('runtime_inventory_before_native"] = helper.verify_runtime_inventory')<code.index("        def stage("))
    ck("workflow/read_only_permissions","permissions:\n  contents: read\n  actions: read\n" in workflow)
    ck("workflow/no_persisted_credentials","persist-credentials: false" in workflow)
    ck("workflow/only_owned_push","on:\n  push:\n    branches: ["+pins["proposed_branch"]+"]" in workflow and "workflow_dispatch:" not in workflow)
    ck("workflow/repository_attempt_guard","github.repository == 'taco-jpg/p196-algorithm' && github.event_name == 'push' && github.run_attempt == 1" in workflow)
    ck("workflow/no_concurrent_cancellation","cancel-in-progress: false" in workflow)
    ck("workflow/exact_runtime_request",workflow.count("gh api repos/taco-jpg/p196-algorithm/actions/artifacts/")==1 and "actions/artifacts/17786433755/zip" in workflow)
    ck("workflow/150_minutes",workflow.count("timeout-minutes: 150")==1)
    ck("workflow/metadata_preflight_before_runtime",workflow.index(' --check\n')<workflow.index("Restore the exact previously exported runtime"))
    ck("workflow/active_workflow_byte_compare","live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()" in workflow)
    ck("workflow/exact_AST_scope",repr(tuple(CODE)) in workflow)
    projection_block=span(workflow,"          text_targets={","          try:\n              texts={}")
    projection={}
    for line in projection_block.splitlines():
        match=re.match(r'\s*("[^"]+"):(.*),$',line)
        if match:
            projection[json.loads(match[1])]=None if match[2]=="None" else json.loads(match[2])
    basename="r64-fourteen-four-zero-output-qualification-native/"
    ck("workflow/exact_nine_projection_paths",len(projection)==9 and not any(FIRST.rsplit(".",1)[1] in n for n in projection))
    ck("workflow/current_source_projection",projection[basename+"lean/"+ZERO.replace(".","/")+".lean"]=={"bytes":63833,"sha256":target["source_sha256"]})
    ck("workflow/current_audit_projection",projection[basename+"lean/Audits/"+ZERO.rsplit(".",1)[1]+".lean"]=={"bytes":8429,"sha256":target["audit_sha256"]})
    allowed=re.search(r"^          allowed_objects=(.*)$",workflow,re.M).group(1)
    ck("workflow/one_exact_new_object",allowed=="{"+json.dumps(basename+"objects/"+ZERO.replace(".","/")+".olean")+"}")
    ck("workflow/seal_before_projection",workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index("          text_targets={"))
    ck("workflow/16MiB_bounds",workflow.count("16*1024*1024")==2)
    ck("workflow/raw_zip_preserved","'kind':'projection_error'" in workflow and "actions/upload-artifact@v4\n        if: always()" in workflow)
    ck("workflow/no_original_endpoints","/actions/runs/" not in workflow and "/actions/jobs/" not in workflow and "/logs" not in workflow)
    author=J("ZERO_OUTPUT_AUTHOR_DATA_CHECKS.json")
    repro=safe_read(evidence,"AUTHOR_DATA_REPRODUCED.json")
    ck("author/whole_reproduction_byte_exact",repro==whole["ZERO_OUTPUT_AUTHOR_DATA_CHECKS.json"])
    ck("author/18647_passed",author["status"]=="PASS" and author["check_count"]==len(author["checks"])==18647 and author["failed"]==[] and all(r["ok"] is True for r in author["checks"]))
    ck("author/unique_record_ids",len({r["id"] for r in author["checks"]})==len(author["checks"]))
    ck("author/no_native_credit",author["current_control_approval"] is None and author["current_native_acceptance"] is None)
    ck("author/recipe_pure_only",recipe["project_execution"] is False and recipe["original_requests"]==recipe["provider_requests"]==recipe["ref_mutations"]==0)
    author_readback=EJ("CURRENT_AUTHOR_READBACK.json")
    author_readback_commit=EJ("CURRENT_AUTHOR_READBACK_COMMIT.json")
    ck("author_readback/exact_genuine_body",fingerprint(safe_read(evidence,"CURRENT_AUTHOR_READBACK.json"))["sha256"]=="a933f0284c961fcaf5f99c56f076798c97998ec04cf0dea00ef6c683ef84340b")
    ck("author_readback/actual_sidecar",author_readback_commit["sha"]=="792e7d73117b67f66e0f8c6e2b00ae9c80c39d20" and [p["sha"] for p in author_readback_commit["parents"]]==[CANDIDATE])
    ck("author_readback/current_candidate",author_readback["candidate"]["commit"]==CANDIDATE and author_readback["candidate"]["tree"]==CANDIDATE_TREE and author_readback["candidate"]["packet_tree"]==PACKET_TREE and author_readback["candidate"]["root"]==ROOT)
    ck("author_readback/current_counts",author_readback["current_counts"]["files"]==3092 and author_readback["current_counts"]["pins"]==3091 and author_readback["current_counts"]["immutable_approval_rows"]==3090 and author_readback["current_counts"]["code_hashes"]==7)
    ck("author_readback/current_scope",author_readback["scope"]==SCOPE and author_readback["boundaries"]["enabled"] is False and author_readback["boundaries"]["current_control_approval"] is None)
    ck("author_readback/precise_remote_coverage",author_readback["coverage"]["fresh_complete_remote_unique_bodies"]==37 and author_readback["coverage"]["fresh_complete_remote_paths"]==38 and author_readback["coverage"]["exact_identity_reused_paths"]==3054)
    ck("author_readback/pure_DATA_only",author_readback["boundaries"]["native_execution"]==0 and author_readback["boundaries"]["original_requests"]==0 and author_readback["boundaries"]["ref_mutations"]==0)
    ck("review/unique_record_ids",len({r["id"] for r in checks})==len(checks))
    failed=[r for r in checks if not r["ok"]]
    return {"schema":1,"status":"PASS" if not failed else "FAIL","candidate":CANDIDATE,"packet_tree":PACKET_TREE,
            "scope":SCOPE,"check_count":len(checks),"failed":failed,"checks":checks,
            "whole_text_count":len(whole),"whole_text_bytes":sum(map(len,whole.values())),
            "actual_file_count":len(actual),"actual_directory_count_excluding_packet_root":len(git_dirs),
            "whole_input_bindings":[{"path":n,**fp(n)} for n in whole],
            "current_author_records":18647,"author_report_byte_exact":repro==whole["ZERO_OUTPUT_AUTHOR_DATA_CHECKS.json"],
            "fresh_binary_reads":0,"execution_scope":"PURE_SAVED_DATA_ONLY_NO_PROJECT_AST_HELPER_LEAN_MODEL_PROVIDER_ORIGINAL_OR_REF",
            "native_acceptance":False}


if __name__=="__main__":
    result=verify(Path(sys.argv[1]),Path(sys.argv[2]))
    Path(sys.argv[3]).write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ("status","check_count","failed","whole_text_count","whole_text_bytes")}))
    raise SystemExit(0 if not result["failed"] else 1)

