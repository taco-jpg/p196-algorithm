import hashlib
import json
import os
from pathlib import Path
import re
import stat
import time
import zipfile

BASE = Path(__file__).resolve().parent
CFG = json.loads((BASE / "REVIEW_INPUT.json").read_text())
E = CFG["context"]
checks = []
started = time.monotonic()

def check(name, passed, detail=None):
    row = {"check": name, "passed": bool(passed)}
    if detail is not None:
        row["detail"] = detail
    checks.append(row)
    return bool(passed)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def fp(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def file_hash(path):
    h = hashlib.sha256()
    n = 0
    with Path(path).open("rb") as fh:
        for data in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(data)
            n += len(data)
    return {"bytes": n, "sha256": h.hexdigest()}

def canon(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

def pretty(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()

def put(name, value):
    with (BASE / name).open("x", encoding="utf-8") as fh:
        json.dump(value, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
        fh.flush()
        os.fsync(fh.fileno())

def safe(name):
    return bool(name) and not name.startswith("/") and "\\" not in name and "\0" not in name and ":" not in name and all(p not in ("", ".", "..") for p in name.split("/"))

outer = file_hash(CFG["outer_path"])
check("outer.exact_provider_bytes", outer["bytes"] == CFG["expected_outer"]["bytes"])
check("outer.exact_provider_sha256", outer["sha256"] == CFG["expected_outer"]["sha256"])
if not all(x["passed"] for x in checks):
    put("ARTIFACT_REVIEW_FAILED_EARLY.json", {"checks": checks, "status": "REJECTED_OUTER_IDENTITY"})
    raise RuntimeError("outer identity")
with zipfile.ZipFile(CFG["outer_path"]) as z:
    infos = z.infolist()
    check("outer.sole_expected_member", len(infos) == 1 and infos[0].filename == CFG["expected_inner_name"])
    info = infos[0]
    check("outer.inner_size", info.file_size == CFG["reported_inner"]["bytes"])
    check("outer.inner_crc", format(info.CRC, "08x") == CFG["reported_inner"]["crc32"])
    check("outer.inner_regular0644", stat.S_IFMT(info.external_attr >> 16) == stat.S_IFREG and stat.S_IMODE(info.external_attr >> 16) == 0o644)
    h = hashlib.sha256()
    n = 0
    with z.open(info) as fh:
        for data in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(data)
            n += len(data)
    inner_from_outer = {"bytes": n, "sha256": h.hexdigest()}
inner = file_hash(CFG["inner_path"])
check("inner.exact_outer_member_bytes", inner == inner_from_outer)

selected = set(E["compact_decoder"]["expected_projection"]["paths"])
needed = selected | {E["bootstrap"] + p for p in E["reference_bindings"]}
needed |= {E["bootstrap"] + "INDEPENDENT_CONTROL_REVIEW.json", "runtime-evidence/runtime_manifest.json"}
bodies = {}
inventory = []
with zipfile.ZipFile(CFG["inner_path"]) as z:
    infos = z.infolist()
    names = [x.filename for x in infos]
    check("inner.exact_member_count", len(infos) == CFG["reported_inner"]["members"])
    check("inner.exact_uncompressed_count", sum(x.file_size for x in infos) == CFG["reported_inner"]["uncompressed_bytes"])
    check("inner.no_duplicate_names", len(names) == len(set(names)))
    check("inner.safe_regular_names", all(safe(x.filename) and stat.S_IFMT(x.external_attr >> 16) in (0, stat.S_IFREG) for x in infos))
    for info in infos:
        h = hashlib.sha256()
        g = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
        data_parts = [] if info.filename in needed else None
        count = 0
        with z.open(info) as fh:
            for data in iter(lambda: fh.read(1024 * 1024), b""):
                h.update(data)
                g.update(data)
                count += len(data)
                if data_parts is not None:
                    data_parts.append(data)
        if count != info.file_size:
            raise RuntimeError("member length " + info.filename)
        row = {"path": info.filename, "bytes": count, "sha256": h.hexdigest(),
               "git_blob_sha1": g.hexdigest(), "crc32": format(info.CRC, "08x"),
               "original_zip_mode_raw": info.external_attr >> 16,
               "original_permission_mode": stat.S_IMODE(info.external_attr >> 16)}
        inventory.append(row)
        if data_parts is not None:
            bodies[info.filename] = b"".join(data_parts)
check("inner.every_member_crc_read", len(inventory) == len(infos))
rows = {x["path"]: x for x in inventory}
check("selected.all_nine_real_members", len(selected) == 9 and selected <= set(bodies))

def text(path):
    return bodies[path].decode("utf-8")
def obj(path):
    return json.loads(text(path))
def meta(path):
    return {"bytes": rows[path]["bytes"], "sha256": rows[path]["sha256"]}
def bind(path, expected):
    actual = fp(bodies[path])
    check("identity:" + path, all(actual[k] == expected[k] for k in ("bytes", "sha256", "git_blob_sha1") if k in expected))
    return actual

run = obj(E["paths"]["run"])
exported = obj(E["paths"]["export_manifest"])
active = obj(E["bootstrap"] + "gate_pins.json")
control = obj(E["bootstrap"] + "INDEPENDENT_CONTROL_REVIEW.json")
accepted = obj(E["bootstrap"] + "accepted_imports.json")
closure = obj(E["bootstrap"] + "EXACT_SOURCE_CLOSURE.json")
req = obj(E["bootstrap"] + "CONTROL_REVIEW_REQUIREMENTS.json")
source_review = obj(E["bootstrap"] + "twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json")
source = text(E["paths"]["source"])
audit = text(E["paths"]["audit"])
bind(E["bootstrap"] + "gate_pins.json", CFG["expected_active_pins"])
bind(E["bootstrap"] + "INDEPENDENT_CONTROL_REVIEW.json", CFG["authority"]["control"])
check("control.actual_current_scope", control["approved_scope"] == E["scope"] and control["approved_limits"] == E["limits"] and control["status"] == req["required_status"])
check("control.exact_fence2", control["approved_native_task_fence"] == 2 and CFG["live_preexecution_claim"]["fence"] == 2)
check("control.entire_immutable_map", control["approved_immutable_input_sha256"] == {p:h for p,h in active["files"].items() if p != "INDEPENDENT_CONTROL_REVIEW.json"})
check("control.entire_code_map", control["approved_code_sha256"] == {p:active["files"][p] for p in req["code_files"]})
normalized = json.loads(json.dumps(active))
for k in ("enabled", "activation_blockers", "control_review"):
    normalized[k] = CFG["disabled_pin_fields"][k]
normalized["files"]["INDEPENDENT_CONTROL_REVIEW.json"] = CFG["disabled_pin_fields"]["review_file_pin"]
check("active.exact_four_field_inverse", fp(pretty(normalized))["sha256"] == E["reference_bindings"]["gate_pins.json"]["sha256"])
check("active.enabled", active["enabled"] is True and active["activation_blockers"] == [])
for p, expected in E["reference_bindings"].items():
    if p != "gate_pins.json":
        bind(E["bootstrap"] + p, expected)
check("source.complete_original_byte_equality", bodies[E["paths"]["source"]] == bodies[E["bootstrap"] + E["target"]["source_file"]])
check("audit.complete_original_byte_equality", bodies[E["paths"]["audit"]] == bodies[E["bootstrap"] + E["target"]["audit_file"]])

check("run.exact_current_head", run["source_commit"] == CFG["actual"]["head"] and run["pins_sha256"] == CFG["expected_active_pins"]["sha256"])
check("run.passed_one_module_three_stages", run["schema"] == "p196-r64-fourteen-three-nine-seven-twentieth-fourteen-native-v1-receipt" and run["status"] == "passed" and run["scope"] == E["scope"] and run["native_processes_started"] == 3 and run["native_launch_attempts"] == 3)
check("run.no_old_native_actions", all(run[k] == 0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes")) and run["canonical_activation"] is False)
check("run.unknown_runtime_provenance_preserved", run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)

members = exported["members"]
check("export.schema_status", exported["schema"] == "p196-r64-fourteen-three-nine-seven-twentieth-fourteen-evidence-export-v1" and exported["job_status"] == "success")
check("export.full_real_archive_domain", set(rows) == set(members) | {E["paths"]["export_manifest"]})
bad_manifest = [p for p,m in members.items() if p not in rows or meta(p) != m]
check("export.all_member_hashes_match_real_bytes", not bad_manifest, {"member_count": len(members), "mismatches": bad_manifest[:10]})
check("export.no_old_roots_or_runtime_archive", exported["old_import_roots_exported"] is False and exported["provider_cache_exported"] is False and exported["runtime_binary_archive_exported"] is False)
check("export.sole_new_object", exported["allowed_new_objects"] == [E["paths"]["object"]] and [p for p in rows if p.endswith(".olean")] == [E["paths"]["object"]])
check("export.no_trace", E["paths"]["trace"] not in rows)
expected_omitted = sorted(E["bootstrap"] + p for p in active["files"] if p.endswith(".olean"))
omitted = exported["omitted_regular_files"]
check("export.exact_old_object_omissions", sorted(x["path"] for x in omitted if x["reason"] == "not_the_new_object") == expected_omitted)
check("export.only_defined_omissions", all(safe(x["path"]) and ((x["reason"] == "not_the_new_object" and x["path"] in expected_omitted) or (x["reason"] == "python_cache" and (re.search(r"\.py[co]$",x["path"]) or "__pycache__" in x["path"].split("/")))) for x in omitted))
bootstrap_actual = sorted(p[len(E["bootstrap"]):] for p in members if p.startswith(E["bootstrap"]))
bootstrap_expected = sorted([p for p in active["files"] if not p.endswith(".olean")] + ["gate_pins.json"])
check("bootstrap.exact_current_file_domain", bootstrap_actual == bootstrap_expected)
bad_bootstrap = [p for p,h in active["files"].items() if not p.endswith(".olean") and rows.get(E["bootstrap"]+p,{}).get("sha256") != h]
check("bootstrap.all_current_physical_hashes", not bad_bootstrap, {"count": len(bootstrap_expected), "mismatches": bad_bootstrap[:10]})

check("imports.exact62_snapshot", len(accepted["imports"]) == 62 and run["accepted_import_count"] == 62 and run["accepted_import_snapshot"] == E["expected_snapshot"])
check("imports.original_authority", run["original_acceptance_authority"] == accepted["authority"])
check("imports.graph63", run["source_graph"] == E["expected_graph"] == closure["graph"] and len(run["source_graph"]) == 63)
native_root = run["lean_path"].removesuffix("/objects")
runner_root = native_root.removesuffix("/" + E["stem"] + "-native")
import_root = runner_root + "/" + E["stem"] + "-native-imports/"
check("native.exact_work_roots", native_root.startswith("/") and native_root.endswith("/" + E["stem"] + "-native") and run["project_lean_roots"] == [native_root + "/objects"])
links = {p:{"target":import_root+p,"object_sha256":h} for p,h in E["expected_snapshot"].items()}
check("imports.exact62_links", run["accepted_import_links"] == links)
for row in accepted["imports"]:
    rel = row["module"].replace(".","/")
    p = E["prefix"] + "evidence/imports/" + rel + ".lean"
    check("imports.original_source:" + row["module"], meta(p) == {"bytes":row["source"]["bytes"],"sha256":row["source"]["sha256"]})
    check("imports.same_object:" + row["module"], run["accepted_import_snapshot"][rel+".olean"] == row["object"]["sha256"] and run["accepted_import_links"][rel+".olean"]["object_sha256"] == row["object"]["sha256"])
check("imports.intake_digest", rows[E["prefix"]+"evidence/imports/intake.json"]["sha256"] == run["intake_sha256"])

runtime_manifest = obj(E["bootstrap"]+"runtime_manifest.json")
runtime_records = {r["path"]:r for r in runtime_manifest["files"]}
check("runtime.manifest_fixed_inventory", len(runtime_manifest["files"]) == 5145 and sha(canon(runtime_records).encode()) == E["runtime_records_sha256"])
parents = ["runtime/checker","runtime/system-libraries","runtime/system-libraries/usr","runtime/system-libraries/usr/lib","runtime/system-libraries/usr/lib/x86_64-linux-gnu","runtime/toolchain"]
expected_runtime = {"status":"passed","manifest_sha256":E["runtime_manifest_identity"]["sha256"],"declared_records":5145,"actual_entries":5151,"declared_regular_files":4672,"hydrator_parent_directories":{p:{"path":p,"type":"directory","mode":493} for p in parents},"expected_records_sha256":E["runtime_records_sha256"],"actual_records_sha256":E["runtime_records_sha256"],"missing":[],"extra":[],"changed":[],"provenance_fields":"Original source/source_target retained from the exact pinned manifest."}
check("runtime.actual_before", run["runtime_inventory_before_native"] == expected_runtime)
check("runtime.actual_pins", run["runtime"] == E["runtime"])
bind("runtime-evidence/runtime_manifest.json", E["runtime_manifest_identity"])

endpoint = E["endpoint"]["endpoint"]
short = endpoint.rsplit(".",1)[1]
source_type = source.split("theorem "+short,1)[1].split(" := by",1)[0]
audit_type = audit.split("\nexample",1)[1].split(" :=",1)[0]
check("fulltype.source_exact", source_type == E["endpoint"]["literal_type"] == source_review["complete_source_type"] == source_review["full_type"] and sha(source_type.encode()) == E["endpoint"]["literal_type_sha256"])
check("fulltype.literal_audit_exact", audit_type == E["endpoint"]["audit_literal_type"] == source_review["complete_literal_audit_type"] == source_review["full_literal_type"] and sha(audit_type.encode()) == E["endpoint"]["audit_literal_type_sha256"])
check("fulltype.17_14_five", E["endpoint"]["explicit_arguments"] == source_review["original_binders"] == 17 and E["endpoint"]["proof_premises"] == source_review["original_premises"] == 14 and E["endpoint"]["conclusion_implications"] == source_review["original_conclusion_implications"] == 5)
check("fulltype.no_new_premises", E["endpoint"]["additional_public_premises"] == source_review["additional_public_premises"] == 0 and E["endpoint"]["new_public_premises"] == source_review["new_public_premises"] == [])
check("fulltype.original_telescope", source_type.startswith(E["endpoint"]["public_telescope"]) and audit_type.startswith(E["endpoint"]["public_telescope"]) and source_review["public_telescope"] == E["endpoint"]["public_telescope"])
check("fulltype.explicit_literal_application", endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree" in audit)

module = E["target"]["module"]
label = module.rsplit(".",1)[1]
object_rel = module.replace(".","/")+".olean"
object_pin = fp(bodies[E["paths"]["object"]])
object_map = {object_rel:object_pin["sha256"]}
stages = run["stages"]
check("native.exact_stage_order", [[s["module"],s["stage"]] for s in stages] == [[module,s] for s in E["stage_order"]])
axioms = {}
stage_summary = []
for s in stages:
    stage = s["stage"]
    p = E["prefix"]+"evidence/"+label+"."+stage+".log"
    log = text(p)
    command = [E["checker"],module] if stage=="official_replay" else ([E["compiler"]]+E["flags"]+["Audits/"+label+".lean"] if stage=="imported_audit" else [E["compiler"]]+E["flags"]+["-o",native_root+"/objects/"+object_rel,module.replace(".","/")+".lean"])
    check("native.command_status:"+stage, s["command"] == command and s["cwd"] == native_root+"/lean" and s["status"] == "passed" and s["returncode"] == 0 and s.get("timeout") is not True and "launch_error" not in s and 0 <= s["seconds"] <= E["limits"]["wall_seconds"])
    check("native.original_log_hash:"+stage, s["log"] == p.rsplit("/",1)[1] and s["log_sha256"] == rows[p]["sha256"])
    if stage == "official_replay":
        check("native.replay_empty", log == "")
    else:
        match = re.fullmatch(re.escape("'"+endpoint+"'")+" (?:depends on axioms:\\s*\\[([^\\]]*)\\]|does not depend on any axioms)\\s*",log)
        names = [x.strip() for x in (match.group(1) or "").split(",") if x.strip()] if match else None
        axioms[stage] = names
        check("native.exact_endpoint_axioms:"+stage, names is not None and len(names)==len(set(names)) and all(x in E["allowed_axioms"] for x in names) and "sorryAx" not in log)
    pc = s["postcheck"]
    check("native.same_object_and62:"+stage, pc["status"] == "passed" and pc["accepted_import_count"] == 62 and pc["actual_link_count"] == 62 and pc["new_object_hashes"] == object_map and pc["failures"] == [] and pc["mode_failures"] == [] and pc["restored_objects"] == {"status":"passed","count":62})
    check("native.runtime_after:"+stage, pc["runtime"] == expected_runtime)
    stage_summary.append({"stage":stage,"returncode":s["returncode"],"seconds":s["seconds"],"command":s["command"],"cwd":s["cwd"],"log":rows[p]})
check("native.compile_audit_same_axioms", axioms.get("compile") == axioms.get("imported_audit") and isinstance(axioms.get("compile"),list))
target = {"module":module,"status":"passed","source_sha256":E["target"]["source_sha256"],"audit_sha256":E["target"]["audit_sha256"],"object_sha256":object_pin["sha256"],"trace_sha256":None,"canonical_replay_key":None,"endpoint_axioms":{endpoint:axioms.get("imported_audit")}}
check("native.exact_passed_target", run["targets"] == [target])
check("native.final_postcheck", run["latest_postcheck"] == stages[-1]["postcheck"] and run["latest_postcheck"]["new_object_hashes"] == object_map)
for p in sorted(selected):
    check("original.regular_permission_mode:"+p, stat.S_IFMT(rows[p]["original_zip_mode_raw"]) == stat.S_IFREG and rows[p]["original_permission_mode"] == (rows[p]["original_zip_mode_raw"] & 4095))

bootstrap_receipts = []
for line in text(E["paths"]["bootstrap_log"]).splitlines():
    if line.lstrip().startswith("{"):
        bootstrap_receipts.append(json.loads(line))
check("bootstrap.real_preflight", any(r.get("status")=="preflight_passed" and r.get("scope")==E["scope"] and r.get("native_processes_started")==0 for r in bootstrap_receipts))
check("bootstrap.no_native_or_new_provider", all(r.get("native_processes_started",0)==0 and r.get("new_provider_requests",0)==0 and r.get("status","passed") in ("passed","preflight_passed") for r in bootstrap_receipts))

put("COMPLETE_ORIGINAL_MEMBER_INVENTORY.json", inventory)
put("SELECTED_ORIGINAL_MEMBERS.json", [rows[p] for p in sorted(selected)])
failed = [r for r in checks if not r["passed"]]
report = {"schema":1,"status":"PASS_TRUE_ARTIFACT_CORE_PENDING_RAW_TERMINAL_METADATA_AND_IMMUTABLE_CUSTODY" if not failed else "REJECTED_TRUE_ARTIFACT_CORE",
          "review_input_mode":"TRUE_ORIGINAL_ARCHIVE_MEMBERS_NO_SYNTHETIC_STDOUT",
          "actual":CFG["actual"],"outer":outer,"inner":inner,"inner_member_count":len(inventory),
          "all_inner_crc_reads_complete":True,"all_manifest_physical_hashes_checked":len(members),
          "source":fp(bodies[E["paths"]["source"]]),"audit":fp(bodies[E["paths"]["audit"]]),
          "new_object":object_pin,"stages":stage_summary,"endpoint_axioms":axioms,
          "scope":E["scope"],"limits":E["limits"],"accepted_import_count":62,"graph_nodes":63,
          "original_binders":17,"original_premises":14,"original_conclusion_implications":5,
          "full_source_type":source_type,"full_literal_audit_type":audit_type,"public_telescope":E["endpoint"]["public_telescope"],
          "checks":checks,"check_count":len(checks),"failed":failed,
          "acquisition_history":CFG["acquisition_history"],
          "reviewer_execution":{"artifact_review":1,"provider_requests":0,"compact_decoder":0,"log_verifier":0,"Lean":0,"native":0,"old_suites":0},
          "original_log_body_custody":"unknown; slot consumed; no reconstruction",
          "archive_full_inner_inflation_claimed":True,"native_acceptance":False,
          "remaining":["Root immutable custody/projection identity","complete saved terminal run/job metadata","saved actual acquisition ledger"],
          "seconds":time.monotonic()-started}
put("ARTIFACT_CORE_REVIEW.json", report)
print(json.dumps({"status":report["status"],"check_count":len(checks),"failed":failed,"outer":outer,"inner":inner,"object":object_pin,"stages":[{"stage":s["stage"],"seconds":s["seconds"],"returncode":s["returncode"]} for s in stages],"review_seconds":report["seconds"]}))
