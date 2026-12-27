#!/usr/bin/env python3
"""Independent DATA review; no project/controller/helper/Lean/model execution."""
import hashlib,json,pathlib,re,stat,sys
CANDIDATE="d57b432b05a1a36a44bc1333c91a1ef74d0378ae"
TREE="e48acd2542eab0a546e8c5b308b856d87400f7fa"
PACKET_TREE="cdf82c5e6ffb01bd761fa855da8b0e44f97ab8e8"
BASELINE="efa1e15406cf1a6f769a479aec0f32d1ca5c2e2a"
BASE_TREE="2a6b4a0c946109e468becf5d5394c9ac27a0c37b"
ROOT="research/checkpoints/f86-fourteen-first-departure-output-qualification-native-20261225"
STATUS="PASS_FOURTEEN_FIRST_DEPARTURE_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE"
SCOPE={"accepted_inputs":54,"new_modules":2,"new_endpoints":2,"native_stages":6}
LIMITS={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
PREFIX="P196.Actual196NongrowthAdjacency."
FIRST=PREFIX+"OuterElevenTenEightSeventeenFourteenNineFirstDeparture"
SECOND=PREFIX+"OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion"
CODE=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original53/run_gate.py","original53/original51/run_gate.py","original53/original51/original50/run_gate.py"]
def pairs(items):
    d={}
    for k,v in items:
        if k in d: raise ValueError("Duplicate JSON key: "+k)
        d[k]=v
    return d
def parse(s): return json.loads(s,object_pairs_hook=pairs)
def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return {"mode":"100644","bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def tree_identity(rows):
    root={}
    for r in rows:
        parts=r["path"].split("/");node=root
        for part in parts[:-1]: node=node.setdefault(part,{})
        if parts[-1] in node: raise ValueError("Duplicate tree path")
        node[parts[-1]]=r
    trees={}
    def walk(node,path):
        entries=[]
        for name,value in node.items():
            if "git_blob_sha1" in value: entries.append((name,"blob",value["mode"],value["git_blob_sha1"]))
            else: entries.append((name,"tree","40000",walk(value,(path+"/" if path else "")+name)))
        entries.sort(key=lambda r:(r[0]+("/" if r[1]=="tree" else "")).encode())
        raw=b"".join(mode.encode()+b" "+name.encode()+b"\0"+bytes.fromhex(sha) for name,kind,mode,sha in entries)
        sha=hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest();trees[path]=sha;return sha
    return walk(root,""),trees
def review(packet,evidence):
    checks=[];whole={}
    def ck(name,passed):
        checks.append({"name":name,"passed":bool(passed)})
    def eq(name,a,b): ck(name,a==b)
    def read(name):
        rel=pathlib.PurePosixPath(name)
        if rel.is_absolute() or rel.as_posix()!=name or any(x in ("",".","..") for x in rel.parts) or "TRANSFER_PRIVATE" in name: raise ValueError("Unsafe input path")
        p=packet/name
        if p.is_symlink() or not p.is_file(): raise ValueError("Not a regular input: "+name)
        raw=p.read_bytes();whole[name]=pin(raw);return raw.decode("utf-8")
    recipe=parse(read("OUTPUT_QUALIFICATION_DATA_INPUT_RECIPE.json"))
    files={n:read(n) for n in recipe["files"]}
    def J(n):
        if n not in files: files[n]=read(n)
        return parse(files[n])
    current=parse((evidence/"RAW_CURRENT_PACKET.json").read_text())
    baseline=parse((evidence/"RAW_BASELINE_PACKET.json").read_text())
    commit=parse((evidence/"RAW_CURRENT_COMMIT.json").read_text())
    ancestry=parse((evidence/"RAW_ANCESTRY_AND_OUTSIDE.json").read_text())
    pins=J("gate_pins.json");req=J("CONTROL_REVIEW_REQUIREMENTS.json")
    oldpins=J("prior_failed54/gate_pins.json");oldreview=J("prior_failed54/INDEPENDENT_CONTROL_REVIEW.json")
    bodymap=J("BODY_BINDINGS.json");excluded=bodymap["excluded_paths"]
    rows=bodymap["rows"]+[{"path":n,**pin(files[n])} for n in excluded]
    rows.sort(key=lambda r:r["path"]);rmap={r["path"]:r for r in rows}
    actual={r["path"]:r for r in current["tree"] if r["type"]=="blob"}
    oldactual={r["path"]:r for r in baseline["tree"] if r["type"]=="blob"}
    eq("actual_current_commit",commit["sha"],CANDIDATE);eq("actual_whole_tree",commit["tree"]["sha"],TREE)
    eq("actual_sole_parent",[p["sha"] for p in commit["parents"]],["8d3c9fa57c3a77787a69b3640bcd965412de79bf"])
    eq("actual_packet_sha",current["sha"],PACKET_TREE);ck("raw_current_untruncated",current.get("truncated") is False)
    eq("actual_baseline_sha",baseline["sha"],BASE_TREE);ck("raw_baseline_untruncated",baseline.get("truncated") is False)
    eq("current_blob_count",len(actual),2975);eq("current_raw_entry_count",len(current["tree"]),3594);eq("baseline_blob_count",len(oldactual),2870)
    eq("current_row_universe",set(rmap),set(actual));eq("current_pin_universe",set(pins["files"])|{"gate_pins.json"},set(actual))
    eq("author_map_same",bodymap,J("SOURCE_MANIFEST.json"))
    eq("four_map_exclusions",excluded,sorted(["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]))
    eq("complete_requirements_counts",[req["current_file_count"],req["pin_count"],req["immutable_approval_count"]],[2975,2974,2973])
    for r in rows:
        name=r["path"];a=actual[name]
        ck("raw_git_identity:"+name,a["sha"]==r["git_blob_sha1"] and a["size"]==r["bytes"] and a["mode"]==r["mode"]=="100644")
        ck("safe_current_path:"+name,not name.startswith("/") and ".." not in name.split("/") and "TRANSFER_PRIVATE" not in name and "\\" not in name)
        if name!="gate_pins.json": eq("operative_current_pin:"+name,pins["files"][name],r["sha256"])
    recomputed,trees=tree_identity(rows);eq("independent_complete_tree_reconstruction",recomputed,PACKET_TREE)
    for a in current["tree"]:
        if a["type"]=="tree": eq("actual_nested_tree:"+a["path"],(a["mode"],a["sha"]),("040000",trees[a["path"]]))
    eq("exact_recipe_count",len(recipe["files"]),144)
    eq("ordered_recipe_inputs",list(files),recipe["files"])
    for name,identity in whole.items(): eq("whole_current_text:"+name,identity,{k:rmap[name][k] for k in identity})
    eq("whole_recipe_bytes",sum(pin(files[n])["bytes"] for n in recipe["files"]),20048512)
    history=J("ACTUAL54_BASELINE_PRESERVATION.json")
    eq("retained_baseline_identity",[history["baseline_commit"],history["baseline_packet_tree"],len(history["rows"])],[BASELINE,BASE_TREE,2870])
    eq("complete_retained_baseline_paths",{r["path"] for r in history["rows"]},set(oldactual))
    moved=[];same=[]
    for r in history["rows"]:
        name=r["path"];a=oldactual[name];now=actual[r["retained_at"]]
        ck("original_actual_git:"+name,a["sha"]==r["git_blob_sha1"] and a["size"]==r["bytes"] and a["mode"]==r["mode"])
        ck("exact_retained_original:"+name,now["sha"]==a["sha"] and now["mode"]==a["mode"] and now["size"]==a["size"] and pins["files"][r["retained_at"]]==r["sha256"])
        eq("original_pin:"+name,r["sha256"],pin(files["prior_failed54/gate_pins.json"])["sha256"] if name=="gate_pins.json" else oldpins["files"][name])
        (same if r["retained_at"]==name else moved).append(name)
    eq("same_path_baseline_count",len(same),2852);eq("relocated_baseline_count",len(moved),18)
    eq("baseline_review_pin",pin(files["prior_failed54/INDEPENDENT_CONTROL_REVIEW.json"])["sha256"],"5a744486d925c48213c8dff52c954a9dd53ba1415837ee912969db1490e4b5eb")
    eq("baseline_review_status",oldreview["status"],"PASS_FOURTEEN_FIRST_DEPARTURE_ZERO_EXCLUSION54_SOURCE_CONTROL_REVIEW_INACTIVE")
    eq("baseline_review_full_map",oldreview["approved_immutable_input_sha256"],{n:h for n,h in oldpins["files"].items() if n!="INDEPENDENT_CONTROL_REVIEW.json"})
    eq("baseline_review_scope",oldreview["approved_scope"],SCOPE);eq("baseline_review_limits",oldreview["approved_limits"],LIMITS)
    eq("baseline_actual_activation",oldpins["enabled"],True)
    for i,r in enumerate(ancestry["outside_comparisons"]): ck("no_outside_mutation:"+str(i),r["outside_path_unchanged"])
    eq("three_outside_comparisons",len(ancestry["outside_comparisons"]),3)
    eq("spine_packet_join",ancestry["outside_comparisons"][-1]["current_path"]["sha"],PACKET_TREE)
    eq("parent_of_early_source_auth",[p["sha"] for p in ancestry["parent_commit"]["parents"]],["b7c6112b224ab4b1c7bb19b9bbbf4d48e0512a9c"])
    extra=parse((evidence/"RAW_ADDITIONAL_ANCESTRY.json").read_text())
    readback_tree=parse((evidence/"RAW_AUTHOR_READBACK_PACKET.json").read_text())
    def raw_tree_identity(raw):
        entries=sorted(raw["tree"],key=lambda r:(r["path"]+("/" if r["type"]=="tree" else "")).encode())
        data=b"".join(("40000" if r["type"]=="tree" else r["mode"]).encode()+b" "+r["path"].encode()+b"\0"+bytes.fromhex(r["sha"]) for r in entries)
        return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
    def normalized_entries(raw,omit):
        return sorted((r["path"],r["type"],r["mode"],r["sha"],r.get("size")) for r in raw["tree"] if r["path"]!=omit)
    def check_spine(label,commit_record,spine,parts,expected_packet):
        eq(label+":commit_tree",spine[0]["sha"],commit_record["tree"]["sha"])
        for i,(raw,part) in enumerate(zip(spine,parts)):
            eq(label+":tree_hash:"+str(i),raw_tree_identity(raw),raw["sha"])
            ck(label+":untruncated:"+str(i),raw.get("truncated") is False)
            found=[r for r in raw["tree"] if r["path"]==part]
            eq(label+":unique_path:"+str(i),len(found),1)
            eq(label+":directory_mode:"+str(i),(found[0]["type"],found[0]["mode"]),("tree","040000"))
            eq(label+":joined_path:"+str(i),found[0]["sha"],spine[i+1]["sha"] if i+1<len(spine) else expected_packet)
    check_spine("actual_baseline_spine",extra["baseline_commit"],extra["baseline_spine"],["research","checkpoints","f86-fourteen-first-departure-zero-exclusion-native-20261225"],BASE_TREE)
    eq("baseline_commit_snapshot_exact",extra["baseline_commit"],ancestry["baseline_commit"])
    check_spine("current_commit_spine",commit,[r["current"] for r in ancestry["path_tree_pairs"]],ROOT.split("/"),PACKET_TREE)
    check_spine("early_commit_spine",ancestry["parent_commit"],[r["parent"] for r in ancestry["path_tree_pairs"]],ROOT.split("/"),extra["early_packet"]["sha"])
    for i,pair in enumerate(ancestry["path_tree_pairs"]):
        eq("recomputed_exact_outside_delta:"+str(i),normalized_entries(pair["current"],ROOT.split("/")[i]),normalized_entries(pair["parent"],ROOT.split("/")[i]))
    early={r["path"]:r for r in extra["early_packet"]["tree"] if r["type"]=="blob"}
    eq("exact_five_early_bodies",len(early),5)
    for n,r in early.items():eq("early_body_unchanged:"+n,{k:r[k] for k in ["mode","sha","size"]},{k:actual[n][k] for k in ["mode","sha","size"]})
    eq("exact_current_additions_after_early",len(set(actual)-set(early)),2970)
    eq("author_readback_commit",extra["author_readback_commit"]["sha"],"47b3abecfaa135cd4d50792fbc1f0014ee0e7b2c")
    eq("author_readback_sole_parent",[p["sha"] for p in extra["author_readback_commit"]["parents"]],[CANDIDATE])
    rbparts=["research","checkpoints","f86-fourteen-first-departure-output-qualification-native-readback-20261225"]
    check_spine("author_readback_spine",extra["author_readback_commit"],extra["author_readback_spine"],rbparts,readback_tree["sha"])
    eq("author_readback_packet_hash",raw_tree_identity(readback_tree),readback_tree["sha"])
    eq("author_readback_three_blobs",len(readback_tree["tree"]),3)
    readback_whole=[]
    for row in readback_tree["tree"]:
        raw=(evidence/"author_readback"/row["path"]).read_bytes();p=pin(raw)
        eq("whole_author_readback_body:"+row["path"],(p["mode"],p["bytes"],p["git_blob_sha1"]),(row["mode"],row["size"],row["sha"]))
        readback_whole.append({"path":"author_readback/"+row["path"],**p})
    for i,raw in enumerate(extra["author_readback_spine"]):
        eq("author_readback_outside_delta:"+str(i),normalized_entries(raw,rbparts[i]),normalized_entries(ancestry["path_tree_pairs"][i]["current"],rbparts[i]))
    author_readback=parse((evidence/"author_readback/SOURCE_READBACK.json").read_text())
    eq("author_readback_current_candidate",author_readback["candidate"]["commit"],CANDIDATE)
    eq("author_readback_current_scope",author_readback["scope"],SCOPE)
    eq("author_readback_counts",[author_readback["current_file_count"],author_readback["pin_count"],author_readback["immutable_approval_count"],author_readback["code_count"]],[2975,2974,2973,7])
    eq("author_readback_frozen_plan_qualification",author_readback["later_review_routing"]["candidate_modified"],False)
    ck("actual_current_review_routing","Uniform" in author_readback["later_review_routing"]["after_freeze"] and author_readback["later_review_routing"]["Root_retains_final_authentication_activation_original_intake"])
    expected=parse(read("OUTPUT_QUALIFICATION_AUTHOR_DATA_CHECKS.json"))
    reproduced=parse((evidence/"REPRODUCED_AUTHOR_DATA.json").read_text())
    eq("exact_author_report_reproduction",reproduced,expected);eq("author_records",reproduced["check_count"],18432);eq("author_failed",reproduced["failed"],[])

    code=files["run_gate.py"];workflow=files["WORKFLOW.yml"];oldcode=files["prior_failed54/run_gate.py"]
    def inverse(name,delta_name,old_name):
        d=J(delta_name);s=files[name]
        eq("delta_after_identity:"+delta_name,pin(s),d["after"]);eq("delta_before_identity:"+delta_name,pin(files[old_name]),d["before"])
        for i,g in reversed(list(enumerate(d["groups"]))):
            eq("inverse_occurrences:"+delta_name+":"+str(i),s.count(g["after"]),g["occurrences"])
            s=s.replace(g["after"],g["before"])
        eq("whole_inverse:"+delta_name,s,files[old_name])
        for i,g in enumerate(d["groups"]):
            eq("forward_occurrences:"+delta_name+":"+str(i),s.count(g["before"]),g["occurrences"]);s=s.replace(g["before"],g["after"])
        eq("whole_forward:"+delta_name,s,files[name]);return len(d["groups"])
    dc=inverse("run_gate.py","OUTPUT_QUALIFICATION_CONTROLLER_DELTA.json","prior_failed54/run_gate.py")
    dw=inverse("WORKFLOW.yml","OUTPUT_QUALIFICATION_WORKFLOW_DELTA.json","prior_failed54/WORKFLOW.yml")
    eq("current_whole_inverse_counts",[dc,dw],[9,2])
    inverse("run_gate.py","CONTROLLER_DELTA.json","original53/run_gate.py")
    inverse("WORKFLOW.yml","WORKFLOW_DELTA.json","original53/WORKFLOW.yml")
    for dn in ["OUTPUT_QUALIFICATION_CONFIG_DELTA.json","CONFIG_DELTA.json"]:
        d=J(dn);config_current={k:v for k,v in pins.items() if k!="files"}
        for g in reversed(d["groups"]):
            eq("config_presence:"+dn+":"+g["key"],g["key"] in config_current,g["had_after"])
            eq("config_after:"+dn+":"+g["key"],config_current.get(g["key"]),g["after"])
            if g["had_before"]: config_current[g["key"]]=g["before"]
            else: config_current.pop(g["key"],None)
        eq("config_whole_inverse:"+dn,config_current,{k:v for k,v in J(d["before_file"]).items() if k!="files"})
    eq("config_ten_groups",len(J("OUTPUT_QUALIFICATION_CONFIG_DELTA.json")["groups"]),10)
    eq("disabled",pins["enabled"],False);eq("pending_review",J("INDEPENDENT_CONTROL_REVIEW.json")["status"],"PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW")
    eq("current_scope",pins["new_scope"],SCOPE);eq("requirements_scope",req["approved_scope"],SCOPE)
    eq("current_limits",pins["limits"],LIMITS);eq("requirements_limits",req["limits"],LIMITS);eq("runtime_identity_unchanged",pins["runtime"],oldpins["runtime"])
    eq("required_status",req["required_status"],STATUS)
    eq("exact_review_descriptor",pins["control_review"],{"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]})
    eq("seven_code_files",req["code_files"],CODE)
    for n in CODE: eq("current_code_hash:"+n,pin(files[n])["sha256"],req["approved_code_sha256"][n])
    for n in CODE[1:]: eq("unchanged_code_identity:"+n,pins["files"][n],oldpins["files"][n])
    start="        def stage(";end='        need(len(record["targets"])'
    unit=code[code.index(start):code.index(end)];oldunit=oldcode[oldcode.index(start):oldcode.index(end)]
    eq("complete_native_unit",unit,oldunit);eq("native_unit_binding",pin(unit),J("OUTPUT_QUALIFICATION_NATIVE_BINDINGS.json")["native"])
    eq("native_unit_size_sha",[pin(unit)["bytes"],pin(unit)["sha256"]],[3921,"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"])
    eq("restoration_and_main_whole_suffix",code[code.index("def bind_restored("):],oldcode[oldcode.index("def bind_restored("):])
    claim=J("ACTUAL_NATIVE_CLAIM.json")["task"];fin=J("FINALIZATION_CONTRACT.json")
    eq("exact_saved_claim",claim,{"taskId":"p196-r64-first-departure-output-qualification-native-54-2-2","agentNumber":64,"owner":"bowen","fence":1,"expiresAt":1798334592618,"status":"active","resultEventId":None,"updatedAt":1798333692618})
    eq("claim_requirements_join",req["current_claim"],claim);eq("claim_finalization_join",fin["current_claim_snapshot"],claim)
    eq("strict_saved_fence",pins["native_task_fence"],1)
    ck("saved_claim_not_live_lease",fin["snapshot_is_not_a_live_lease_claim"] and fin["claim_recovery_requires_explicit_current_authority_amendment"])
    ck("root_only_finalization",fin["root_only_dispatch_and_intake"] and fin["future_preflight_required"] and fin["current_workflow_is_inactive_packet_text"])
    eq("three_bounded_finalization_actions",len(fin["permitted_finalization"]),3)
    eq("immutable_approval_exclusion",fin["approved_immutable_map_excludes_only"],"INDEPENDENT_CONTROL_REVIEW.json")
    ck("author_maps_qualified_as_snapshots","author-candidate snapshots" in fin["author_maps_after_finalization"])
    # The routing change is a later Root delegation; frozen prose remains historical.
    eq("frozen_original_reviewer_plan",fin["current_control_reviewer"],"Root")
    eq("inherited_readiness_byte_identity",pins["files"]["READINESS.json"],oldpins["files"]["READINESS.json"])
    eq("inherited_readiness_old_task",J("READINESS.json")["current_claim_snapshot"]["taskId"],"p196-r64-fourteen-first-departure-zero-exclusion-native-54-2-2")
    eq("operative_first_source_review",pins["source_authorities"][FIRST]["review_commit"],"becef1a0f5c6abc34314e11eb7d59de9f931a165")
    manifest=J("accepted_imports.json");oldmanifest=J("prior_failed54/accepted_imports.json")
    eq("whole_accepted54_manifest_unchanged",files["accepted_imports.json"],files["prior_failed54/accepted_imports.json"])
    eq("54_original_accepted_records",len(manifest["imports"]),54)
    eq("old53_rows_preserved",manifest["imports"][:-1],J("original53/accepted_imports.json")["imports"])
    for field in ["providers","records"]: eq("original_resolver_field:"+field,manifest[field],J("original53/accepted_imports.json")[field])
    eq("54_source_graph",J("EXACT_SOURCE_CLOSURE.json")["accepted_graph"],{r["module"]:r["imports"] for r in manifest["imports"]})
    fif=manifest["imports"][-1];admission=J("admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json")
    eq("accepted_fifteenth_module",fif["module"],PREFIX+"OuterElevenTenEightSeventeenFourteenFourFifteenthSupport")
    eq("genuine_fifteenth_admission_identity",pin(files["admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json"])["sha256"],"195118c7514caff5d1f03b89ee585fa4b61afae9c5091feb02c432810f42300c")
    eq("genuine_fifteenth_status",admission["status"],"GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION")
    eq("fifteenth_real_count_schema",[admission["accepted_modules"],admission["accepted_endpoints"]],[1,1])
    eq("fifteenth_source_provider_exact",fif["source"],admission["targets"][0]["source"])
    eq("fifteenth_object_provider_exact",fif["object"],admission["targets"][0]["object"])
    for role in ["source","audit","object"]:
        p=admission["targets"][0][role];eq("original_modes:"+role,[p["mode"],p["original_zip_mode"],p["original_permission_mode"]],["100644",33188,420])
        eq("original_provider_commit:"+role,p["commit"],"5482d2455fd98e4dbd9f5b659ed499ec297c2883")
    closure=J("EXACT_SOURCE_CLOSURE.json");graph=closure["graph"]
    eq("exact_graph_counts",[closure[k] for k in ["accepted_inputs","new_modules","endpoints","native_stages","total_nodes","project_edges","standard_edges"]],[54,2,2,6,56,92,5])
    eq("complete_graph_join",graph,{**closure["accepted_graph"],**closure["target_graph"]})
    eq("independent_project_edges",sum(d.startswith("P196.") for ds in graph.values() for d in ds),92)
    eq("independent_standard_edges",sum(d=="Std" for ds in graph.values() for d in ds),5)
    visiting=set();visited=set()
    def visit(n):
        if not n.startswith("P196."): ck("allowed_external:"+n,n=="Std");return
        if n in visiting: raise ValueError("Cyclic project import")
        if n in visited:return
        if n not in graph: raise ValueError("Missing project import")
        visiting.add(n)
        for c in graph[n]:visit(c)
        visiting.remove(n);visited.add(n)
    for n in [FIRST,SECOND]:visit(n)
    eq("exact_reachable_minimum_cone",visited,set(graph))
    ck("Fifth_not_selected",PREFIX+"OuterElevenTenEightSeventeenFourteenFifthColumnSupport" not in graph)
    eq("target_order",[t["module"] for t in pins["targets"]],[FIRST,SECOND])
    eq("zero_target_unchanged",pins["targets"][1],oldpins["targets"][1])
    eq("zero_authority_unchanged",pins["source_authorities"][SECOND],oldpins["source_authorities"][SECOND])
    groups=J("SOURCE_CURRENT_BINDINGS.json")["groups"]
    eq("preserved_five_historical_source_groups",groups[:5],J("prior_failed54/SOURCE_CURRENT_BINDINGS.json")["groups"])
    expected_groups=[("current_source",17,"c81c59263da322d1c0cebb1af537dd4e6fbbdc43"),("current_source_review",20,"f6051751cd88dd2493118b157ddceb38eaf6bf21"),("current_root_authentication",5,"12b714ed9d5419b452c5badf9f8d25badddf45a8"),("failed_attempt",20,"7cce3005a269a35e2bf83a62c1ebb6e1079c91af"),("failed_initial",2,"42e819edf5bea88fadf1e25cff60981b9144b936")]
    eq("five_new_graft_scopes",[(g["prefix"],len(g["files"]),g["packet_tree"]) for g in groups[5:]],expected_groups)
    for g in groups:
        prefix=g["prefix"]+"/"
        eq("complete_graft_paths:"+g["prefix"],{r["path"] for r in g["files"]},{n[len(prefix):] for n in actual if n.startswith(prefix)})
        eq("recomputed_graft_tree:"+g["prefix"],tree_identity(g["files"])[0],g["packet_tree"])
        for r in g["files"]:
            a=actual[r["current_path"]];ck("actual_graft:"+r["current_path"],r["current_path"]==prefix+r["path"] and a["sha"]==r["git_blob_sha1"] and a["mode"]==r["mode"] and a["size"]==r["bytes"] and pins["files"][r["current_path"]]==r["sha256"])
        if g["prefix"] in {x[0] for x in expected_groups}:eq("new_graft_whole_read:"+g["prefix"],sum(n.startswith(prefix) for n in recipe["files"]),len(g["files"]))

    endpoints=J("ENDPOINTS.json")["endpoints"]
    eq("exact_two_complete_endpoints",len(endpoints),2)
    for i,target in enumerate(pins["targets"]):
        auth=pins["source_authorities"][target["module"]];sr=J(auth["file"]);rootauth=J(auth["root_authentication_file"])
        source=files[target["source_file"]];audit=files[target["audit_file"]];endpoint=endpoints[i]
        eq("current_source_identity:"+str(i),[pin(source)["bytes"],pin(source)["sha256"]],[target["source_bytes"],target["source_sha256"]])
        eq("current_audit_identity:"+str(i),[pin(audit)["bytes"],pin(audit)["sha256"]],[target["audit_bytes"],target["audit_sha256"]])
        eq("source_review_actual_schema:"+str(i),(sr["schema"],sr["status"],sr["candidate"]["commit"]),(1,"PASS_UNCOMPILED",auth["candidate_commit"]))
        eq("source_review_actual_body:"+str(i),pin(files[auth["file"]]),{k:auth[k] for k in ["mode","bytes","sha256","git_blob_sha1"]})
        eq("source_review_companion:"+str(i),pin(files[auth["bindings_file"]]),{"mode":"100644","bytes":auth["bindings_bytes"],"sha256":auth["bindings_sha256"],"git_blob_sha1":auth["bindings_git_blob_sha1"]})
        eq("source_review_endpoint:"+str(i),[sr["module"],sr["endpoint"]],[target["module"],target["endpoints"][0]])
        eq("source_review_uncompiled_only:"+str(i),[sr["exact_source_scope"],sr["native_acceptance"],sr["new_public_premises"]],[{"new_modules":1,"endpoints":1},None,0])
        eq("source_review_retains_old:"+str(i),sr[auth["retention_field"]],True)
        eq("real_current_static_schema:"+str(i),sr["static_verification"],auth["static_verification"])
        marker="theorem "+target["endpoints"][0].split(".")[-1];eq("one_source_endpoint:"+str(i),source.count(marker),1)
        eq("one_literal_full_audit:"+str(i),audit.count("\nexample\n"),1)
        st=source.split(marker,1)[1].split(" := by",1)[0];at=audit.split("\nexample",1)[1].split(" :=",1)[0]
        eq("exact_full_source_type:"+str(i),st,sr["complete_source_type"]);eq("exact_full_literal_audit_type:"+str(i),at,sr["complete_literal_audit_type"])
        eq("endpoint_metadata_types:"+str(i),[endpoint["literal_type"],endpoint["audit_literal_type"]],[st,at])
        eq("both_initial_newlines:"+str(i),[st.startswith("\n"),at.startswith("\n")],[True,True])
        eq("source_telescope_scope:"+str(i),[sr["original_binders"],sr["original_premises"],sr["conclusion_implications"]],[17,14,5])
        telescope=endpoint["public_telescope"];eq("telescope_actual_source_review:"+str(i),telescope,sr["public_telescope"])
        eq("actual_binder_count:"+str(i),len(re.findall(r"\([A-Za-z][A-Za-z0-9_]* :",telescope)),17)
        eq("actual_premise_count:"+str(i),len(re.findall(r"\(h[A-Za-z0-9_]* :",telescope)),14)
        ck("actual_telescope_prefix:"+str(i),st.startswith(telescope) and at.startswith(telescope))
        oldep=J("prior_failed54/ENDPOINTS.json")["endpoints"][i]
        eq("whole_public_type_preservation:"+str(i),[st,at,endpoint["literal_support"]],[oldep["literal_type"],oldep["audit_literal_type"],oldep["literal_support"]])
        eq("actual_source_imports:"+str(i),re.findall(r"^import\s+(\S+)\s*$",source,re.M),target["source_imports"])
        eq("actual_audit_imports:"+str(i),re.findall(r"^import\s+(\S+)\s*$",audit,re.M),[target["module"]])
        ck("source_imports_already_admitted:"+str(i),all(n in closure["accepted_graph"] for n in target["source_imports"]))
        eq("source_axiom_print_contract:"+str(i),re.findall(r"^#print axioms\s+(\S+)\s*$",source,re.M),[target["endpoints"][0].split(".")[-1]])
        eq("audit_axiom_print_contract:"+str(i),re.findall(r"^#print axioms\s+(\S+)\s*$",audit,re.M),target["endpoints"])
        eq("root_authentication_body:"+str(i),pin(files[auth["root_authentication_file"]]),auth["root_authentication_identity"])
        eq("root_authentication_authority:"+str(i),[rootauth["status"],rootauth["review_commit"],rootauth["candidate"]["commit"]],[auth["root_authentication_status"],auth["review_commit"],auth["candidate_commit"]])
        eq("root_authentication_not_native_or_controls:"+str(i),[rootauth["native_acceptance"],rootauth["control_approval"]],[False,False])
        eq("root_authentication_types_source:"+str(i),[rootauth["source"]["sha256"],rootauth["audit"]["sha256"]],[target["source_sha256"],target["audit_sha256"]])
    eq("minimal_source53_paired54",[J("current_source_review/INDEPENDENT_SOURCE_REVIEW.json")["scope"]["accepted_inputs"],pins["new_scope"]["accepted_inputs"]],[53,54])
    repair=J("current_source/REPAIR_OPERATIONS.json");restored=files[pins["targets"][0]["source_file"]]
    eq("two_identifier_one_comment_operations",[x["kind"] for x in repair],["identifier_qualification","identifier_qualification","provenance_comment"])
    for i,g in reversed(list(enumerate(repair))):
        eq("source_inverse_unique:"+str(i),restored.count(g["replacement"]),1);restored=restored.replace(g["replacement"],g["old"])
    eq("whole_failed_source_inverse",restored,files["source_first_departure/draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt"])
    eq("entire_audit_unchanged",files[pins["targets"][0]["audit_file"]],files["source_first_departure/draft/FullTypeAudit.lean.txt"])
    eq("current_source_sha",pin(files[pins["targets"][0]["source_file"]])["sha256"],"cadd1294c6a1d51d5b18911baee9c065cea16822488aa443b45a24a9f7892795")
    fr="failed_attempt/projected_originals/r64-fourteen-first-departure-zero-exclusion-native/"
    run=J(fr+"evidence/run.json");slots=J("failed_attempt/ORIGINAL_REQUEST_SLOTS.json")
    eq("failed_original_slot_identity",[slots["actual_run"],slots["actual_job"],slots["actual_head"],slots["attempt"]],[52032595975,160882392092,BASELINE,1])
    eq("original_slots_preserved",[slots["LOG"]["attempts"],slots["ART"]["attempts"]],[1,0])
    eq("saved_log_exact_pin",pin(files["failed_attempt/ORIGINAL_JOB_LOG.txt"])["sha256"],"2de93a32efc0cec321017f990177578918d83249c20b8570c795945753a87efe")
    eq("failed_source_same_bytes",files[fr+"lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean"],restored)
    eq("failed_run_identity",[run["source_commit"],run["pins_sha256"],run["scope"]],[BASELINE,pin(files["prior_failed54/gate_pins.json"])["sha256"],SCOPE])
    eq("failed_stage_scope",[run["status"],run["native_launch_attempts"],run["native_processes_started"],run["targets"],len(run["stages"])],["failed",1,1,[],1])
    stage=run["stages"][0]
    eq("actual_failed_compile",[stage["module"],stage["stage"],stage["status"],stage["returncode"]],[FIRST,"compile","failed",1])
    log=files[fr+"evidence/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.compile.log"]
    eq("actual_compile_log_pin",[pin(log)["bytes"],pin(log)["sha256"]],[3090,"1d4dd408ad9024e8c4185c15b7a68969f39bbf4f8def930f774f9c68cf5a3d1e"])
    eq("actual_compile_log_receipt_join",pin(log)["sha256"],stage["log_sha256"])
    ck("failed_sorryAx_retained","sorryAx" in log)
    eq("old_failure_unaccepted",slots["current_native_outcome"]["accepted_new_endpoints"],0)
    eq("second_target_never_started",slots["current_native_outcome"]["subsequent_target_executed"],False)
    eq("old54_unchanged_postcheck",[run["failure_postcheck"]["status"],run["failure_postcheck"]["accepted_import_count"],run["failure_postcheck"]["new_object_hashes"]],["passed",54,{}])
    eq("runtime5151_unchanged_postcheck",[run["failure_runtime_postcheck"]["status"],run["failure_runtime_postcheck"]["actual_entries"],run["failure_runtime_postcheck"]["actual_records_sha256"]],["passed",5151,"8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"])
    eq("new_native_attempts_zero",J("OUTPUT_QUALIFICATION_ROLES_AND_HISTORY.json")["new_native_attempts"],0)
    eq("no_new_original_acquisition",J("OUTPUT_QUALIFICATION_ROLES_AND_HISTORY.json")["new_original_requests"],0)
    # Whole-code reading is supported by exact substrings and order checks, never code execution.
    constants={
      "SCHEMA":pins["schema"],"TASK":claim["taskId"],"BRANCH":pins["proposed_branch"],
      "CODE":tuple(CODE),"EXACT_TARGETS":[[t["module"],t["source_sha256"],t["audit_sha256"]] for t in pins["targets"]],
      "EXACT_SOURCE_AUTHORITIES":pins["source_authorities"],
      "EXACT_SOURCE_GROUPS":[(g["prefix"],g["packet_tree"],len(g["files"])) for g in groups]}
    for name,value in constants.items():
        eq("exact_current_constant:"+name,next(x for x in code.splitlines() if x.startswith(name+" = ")),name+" = "+repr(value))
    critical={
      "disabled_before_preflight":'if pins.get("enabled") is not True:',
      "first_owned_push":'os.environ.get("GITHUB_EVENT_NAME") == "push"',
      "first_attempt":'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
      "strict_claim_fence":'claim["fence"] == 1',
      "strict_pin_fence":'pins["native_task_fence"] == 1',
      "whole_approval_status":'review.get("status") == "'+STATUS+'"',
      "whole_immutable_approval":'review.get("approved_immutable_input_sha256") == immutable',
      "exact_code_approval":'review.get("approved_code_sha256") == {n:files[n] for n in CODE}',
      "exact_file_inventory":'set(files)|{"gate_pins.json"}',
      "all_symlinks_forbidden":'not any(p.is_symlink() for p in packet.rglob("*"))',
      "native_roots_disjoint":'"Input/runtime/work roots must be disjoint"',
      "new_work_directory":'work.mkdir(parents=True, exist_ok=False)',
      "old54_restore_only":'intake["native_commands_run"] == 0',
      "old54_exact_count":'len(intake["modules"]) == 54',
      "old_objects_readonly":'stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444',
      "no_accepted_recompile":'"old_source_compilations": 0',
      "no_accepted_replay":'"old_replays": 0',
      "one_project_lean_root":'project_lean_roots=[project_path]',
      "one_lean_thread":'LEAN_NUM_THREADS="1"',
      "runtime_inventory_before_native":'helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)',
      "runtime_postcheck":'helper.verify_runtime_inventory(*runtime_context)',
      "old_objects_postcheck":'restore.verify_unchanged(import_root, snapshot)',
      "same_object_replay":'"Same-object replay identity changed"',
      "same_object_audit":'"Same-object imported audit identity changed"',
      "stop_at_first_failure":'raise RuntimeError("Actual stage failure: " + label)',
      "forbid_target_overwrite":'need(not obj.exists() and not obj.is_symlink()',
      "strict_warning_flag":'"-DwarningAsError=true"',
      "strict_autoimplicit_flag":'"-DautoImplicit=false"',
      "synchronous_elaboration":'"-DElab.async=false"',
      "six_launches":'record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6',
      "exact_two_objects":'len(objects) == 2',
      "failure_receipt_saved":'record["status"], record["failure"] = "failed", str(exc)'}
    for name,text in critical.items():ck("controller_guard:"+name,text in code)
    ck("revision_guard_before_full_source_guard",code.index("    validate_output_qualification_revision(packet,pins)")<code.index("    validate_current_source_boundary(packet,pins,files,targets,helper)"))
    ck("preflight_before_any_restoration",code.index("helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)")<code.index("snapshot = restore.restore_accepted_imports("))
    ck("preflight_only_before_restore",code.index('if len(sys.argv) == 4:')<code.index("snapshot = restore.restore_accepted_imports("))
    eq("only_one_subprocess_site",code.count("subprocess.Popen("),1)
    ck("stage_order",unit.index('stage(target, "compile"')<unit.index('stage(target, "official_replay"')<unit.index('stage(target, "imported_audit"'))
    ck("returncode_success_before_new_object",unit.index('if new_object is not None and row["returncode"] == 0:')<unit.index("objects[new_object] = digest(path)"))

    wf_checks={
      "push_only_route":"branches: [research/f86-fourteen-first-departure-output-qualification-native-20261225]",
      "first_attempt_condition":"github.event_name == 'push' && github.run_attempt == 1",
      "contents_read_only":"  contents: read",
      "actions_read_only":"  actions: read",
      "no_cancel_in_progress":"  cancel-in-progress: false",
      "outer150_minutes":"    timeout-minutes: 150",
      "checkout_no_credentials":"          persist-credentials: false",
      "bootstrap_saved_before_check":'cp -a "$P196_TEN_CONTINUATIONS_PACKET" "$RUNNER_TEMP/r64-fourteen-first-departure-output-qualification-bootstrap"',
      "packet_disabled_guard":"pins.get('enabled') is not True",
      "live_workflow_exact":"live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()",
      "mandatory_future_metadata_check":'"$RUNNER_TEMP/r64-fourteen-first-departure-output-qualification-native" --check',
      "unchanged_original_runtime_provider":"actions/artifacts/17786433755/zip",
      "runtime_fail_stops":"if [ \"$P196_R71_BOOTSTRAP_STATUS\" -ne 0 ]; then exit \"$P196_R71_BOOTSTRAP_STATUS\"; fi",
      "native_failure_propagates":'exit "$P196_GLOBAL39_CONTROLLER_STATUS"',
      "manifest_distinguishes_old_roots":"'old_import_roots_exported':False",
      "manifest_distinguishes_provider_cache":"'provider_cache_exported':False",
      "manifest_distinguishes_runtime_binary":"'runtime_binary_archive_exported':False",
      "omit_old_oleans_explicit":"omitted.append({'path':name,'reason':'not_the_new_object'})",
      "seal_zip_before_projection":"with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as archive:",
      "projection_readonly_open":"with zipfile.ZipFile(out,'r') as saved:",
      "CRC_and_SHA_bound":"zlib.crc32(raw)&0xffffffff!=info.CRC",
      "absent_members_remain_absent":"'reason':'absent_from_preserved_original'",
      "partial_objects_unaccepted":"'projected_partial_objects_are_not_accepted':True",
      "projection_no_native_acceptance":"'native_acceptance_claimed':False",
      "projection_failure_retains_archive":"Projection failure never changes the sealed artifact or native acceptance.",
      "archive_upload":"uses: actions/upload-artifact@v4",
      "missing_archive_errors":"if-no-files-found: error"}
    for name,text in wf_checks.items():ck("workflow_guard:"+name,text in workflow)
    ck("no_write_permission","contents: write" not in workflow and "actions: write" not in workflow)
    ck("no_manual_or_pr_dispatch","workflow_dispatch" not in workflow and "pull_request" not in workflow)
    eq("always_preservation_and_upload",workflow.count("if: always()"),2)
    eq("projection_16MiB_bounds",workflow.count("16*1024*1024"),2)
    ck("projection_after_completed_seal",workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index("text_targets={")<workflow.index("with zipfile.ZipFile(out,'r'"))
    policy=J("OUTPUT_AND_PRESERVATION_POLICY.json")
    eq("projection_paths_count",len(policy["post_seal_projection_paths"]),15)
    eq("projection_mapping_path_set",set(policy["post_seal_projection_paths"]),set(policy["post_seal_projection_expectations"]))
    for name,value in policy["post_seal_projection_expectations"].items():
        encoded=json.dumps(name,separators=(",",":"))+":"+("None" if value is None else json.dumps(value,separators=(",",":")))
        ck("actual_projection_mapping:"+name,encoded in workflow)
    eq("projection_actual_repaired_source",policy["post_seal_projection_expectations"]["r64-fourteen-first-departure-output-qualification-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean"],{"bytes":41944,"sha256":"cadd1294c6a1d51d5b18911baee9c065cea16822488aa443b45a24a9f7892795"})
    eq("four_inherited_binary_qualifications",len(policy["old_objects_omitted_only_from_future_export"]),4)
    for r in policy["old_objects_omitted_only_from_future_export"]:
        a=actual[r["path"]];ck("inherited_binary_Git_identity:"+r["path"],a["sha"]==r["git_blob_sha1"] and a["size"]==r["bytes"] and a["mode"]==r["mode"]=="100644")
        eq("inherited_binary_frozen_pin:"+r["path"],pins["files"][r["path"]],r["sha256"])
    helper=files["runtime_helpers.py"]
    helpers={
      "allowed_standard_axioms":'ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}',
      "reject_extra_axioms":"if set(axioms) - ALLOWED_AXIOMS:",
      "exact_axiom_report":"if len(hits) != 1:",
      "reject_duplicate_audits":'if len(reports) != len(target["endpoints"]):',
      "address_space_limit":"resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)",
      "cpu_limit":"resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)",
      "stack_limit":"resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)",
      "one_cpu_affinity":"os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})",
      "exact_runtime5151":"and actual_parents == parents and len(paths) == 5151)",
      "runtime_source_provenance":"source/source_target are pinned archival provenance",
      "immutable_file_checks":"digest(path) != expected",
      "immutable_accepted_objects":'digest(target) != row["object_sha256"]',
      "correct_symlink_target":'os.readlink(path) != row["target"]'}
    for name,text in helpers.items():ck("unchanged_helper_guard:"+name,text in helper)
    eq("helper_resource_constants",next(x for x in helper.splitlines() if x.startswith("MEMORY_BYTES, WALL_SECONDS, STACK_BYTES = ")),"MEMORY_BYTES, WALL_SECONDS, STACK_BYTES = 8 * 1024**3, 1200, 64 * 1024**2")
    # Additional current bodies read by this independent checker are separately identified.
    for n,p in whole.items():eq("complete_independent_body_final:"+n,p,{k:rmap[n][k] for k in p})
    ck("all_local_read_paths_in_actual_candidate",set(whole)<=set(actual))
    failed=[c for c in checks if not c["passed"]]
    result={"schema":1,"status":"PASS_INDEPENDENT_CONTROL_DATA" if not failed else "FAIL_INDEPENDENT_CONTROL_DATA","candidate":CANDIDATE,"check_count":len(checks),"failed":failed,"checks":checks,
       "scope":SCOPE,"whole_recipe_texts":144,"whole_independent_texts":len(whole),"whole_recipe_bytes":sum(pin(files[n])["bytes"] for n in recipe["files"]),
       "actual_git_blobs":len(actual),"actual_git_entries":len(current["tree"]),"actual_baseline_blobs":len(oldactual),"unchanged_baseline_paths":len(same),"relocated_baseline_paths":len(moved),
       "exact_author_reproduction":{"check_count":18432,"ordered_records_equal":reproduced==expected,"failed":len(reproduced["failed"])},
       "whole_current_code_lines":{"run_gate.py":len(code.splitlines()),"WORKFLOW.yml":len(workflow.splitlines())},
       "inverse_groups":{"controller":dc,"workflow":dw,"config":10},
       "code_execution":{"project_controller":0,"project_helpers":0,"Python_AST":0,"Lean":0,"model":0,"native":0,"original_endpoint_requests":0,"ref_mutations":0},
       "qualifications":["Local whole-text coverage is explicit; every other current body is bound by actual Git metadata and retained genuine prior authorities.",
          "Four old binary bodies omitted by the historical export are preserved through exact Git identities; no fresh full binary read is claimed.",
          "Top-level inherited READINESS.json and old author reports are historical baseline artifacts. Current FINALIZATION_CONTRACT, ACTUAL_NATIVE_CLAIM, exact source authorities and executable guards govern this candidate.",
          "Frozen planning prose names Root as reviewer. Root later delegated this independent current control review to Uniform and retained final authentication and sole activation/intake.",
          "The saved fence1 issuance is not a live lease check. Root must verify current same-owned authority and unused route before finalization.",
          "No source acceptance or future provider availability is inferred from this DATA review."]}
    bindings={"schema":1,"candidate":{"commit":CANDIDATE,"tree":TREE,"packet_tree":PACKET_TREE,"root":ROOT},
       "whole_text_bindings":[{"path":n,**whole[n]} for n in sorted(whole)],"all_current_rows":rows,
       "actual_baseline_commit":BASELINE,"actual_baseline_packet":BASE_TREE,"all_baseline_retention_rows":history["rows"],
       "genuine_source_groups":[{"prefix":g["prefix"],"packet_tree":g["packet_tree"],"count":len(g["files"])} for g in groups],
       "native_unit":pin(unit),"controller":pin(code),"workflow":pin(workflow),
       "recipe_identity":pin(files["OUTPUT_QUALIFICATION_DATA_INPUT_RECIPE.json"]),
       "author_checker_identity":pin(files["OUTPUT_QUALIFICATION_AUTHOR_DATA_CHECKER.js"]),
       "author_report_identity":pin(read("OUTPUT_QUALIFICATION_AUTHOR_DATA_CHECKS.json")),
       "author_readback_whole_bodies":readback_whole,
       "independent_report_record_count":len(checks),"qualifications":result["qualifications"]}
    return result,bindings
if __name__=="__main__":
    packet=pathlib.Path(sys.argv[1]).resolve();evidence=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
    result,bindings=review(packet,evidence);out.mkdir(parents=True,exist_ok=True)
    (out/"INDEPENDENT_DATA_CHECKS.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    (out/"INDEPENDENT_BINDINGS.json").write_text(json.dumps(bindings,indent=2,ensure_ascii=False)+"\n")
    print(json.dumps({k:result[k] for k in ["status","check_count","failed","whole_independent_texts","actual_git_blobs","exact_author_reproduction"]}))
    sys.exit(0 if not result["failed"] else 1)

