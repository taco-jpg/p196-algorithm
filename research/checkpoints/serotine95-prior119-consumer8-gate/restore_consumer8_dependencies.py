"""Restore only authentic accepted imports for the excluded consumer8 gate."""
from pathlib import Path
import json, re, stat, tarfile, zipfile

KNOWN = [
 "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix",
 "P196.Actual196NongrowthAdjacency.OuterElevenSupport",
 "P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport",
 "P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory"]
CLASSIFIER = [
 "P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks",
 "P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical",
 "P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit"]
TOOLCHAIN = "leanprover/lean4:v4.19.0"
SUPPORT_VERIFIER = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"

def load(g):
    return json.loads((g.HERE/"EXTENSIONS.json").read_text())

def require_ready(g, scope):
    x = load(g)
    assert x["status"] == "FROZEN"
    assert [m["module"] for m in x["known_accepted_modules"]] == KNOWN
    assert [m["module"] for m in x["classifier"]["modules"]] == CLASSIFIER
    assert (x["base_context_module_count"], x["known_additional_module_count"],
            x["pending_classifier_module_count"], x["total_old_module_count"],
            x["original_source_object_file_count"]) == (186,4,3,193,386)
    c = x["classifier"]
    assert c["status"] == "ACCEPTED_ORIGINAL_STANDALONE_ALL_THREE"
    assert c["acceptance"] == "STANDALONE_ACCEPTED_ALL_THREE"
    assert isinstance(c["run_id"],int) and c["run_id"] > 0
    for key in ("source_commit","evidence_commit"):
        assert g.is_hex(c[key],40), "BLOCKED: original classifier acceptance is not pinned"
    a = c["archive"]
    assert a["format"] == "zip" and a["artifact_id"] == 17807250910
    assert isinstance(a["uncompressed_bytes"],int) and a["uncompressed_bytes"] > 0
    g.relative(a["file"])
    assert g.is_hex(a["git_blob"],40) and g.is_hex(a["sha256"],64)
    assert isinstance(a["bytes"],int) and a["bytes"] > 0
    assert isinstance(a["member_count"],int) and a["member_count"] > 0
    assert a["pinned_member_count"] == a["member_count"]-1
    for key in ("manifest_sha256",):
        assert g.is_hex(a[key],64)
    for key in ("receipt_sha256","context_sha256","actual_run_sha256"):
        assert g.is_hex(c[key],64)
    previous = scope["preceding_gate"]
    assert previous["completed_run_id"] == c["run_id"]
    assert previous["source_commit"] == c["source_commit"]
    assert previous["evidence_commit"] == c["evidence_commit"]
    for m in c["modules"]:
        assert m["acceptance"] == "STANDALONE_ACCEPTED_MODULE"
        assert m["accepted_source_commit"] == c["source_commit"]
        assert isinstance(m["object_bytes"],int) and m["object_bytes"] > 0
        assert g.is_hex(m["object_sha256"],64)
        assert m["trace"] is None and m["canonical_replay_key"] is None
    for value in x["policy"].values():
        assert value is not None
    assert x["policy"]["accepted_dependency_builds"] == 0
    assert x["policy"]["accepted_dependency_replays"] == 0
    assert x["policy"]["synthetic_lake_traces"] == 0
    assert x["policy"]["synthetic_ledgers"] == 0
    assert scope["root_control_review"] == "PASS"
    return x

def read_archive(g, label, spec, style):
    path = g.HERE/g.relative(spec["file"])
    g.check(path,spec["sha256"],spec["bytes"])
    assert g.git("rev-parse","HEAD:"+str(path.relative_to(g.ROOT))).decode().strip() == spec["git_blob"]
    bodies = {}
    if style == "classifier5":
        assert spec["format"] == "zip"
        with zipfile.ZipFile(path,"r") as archive:
            members = archive.infolist()
            assert len(members) == len({m.filename for m in members}) == spec["member_count"]
            assert sum(m.file_size for m in members) == spec["uncompressed_bytes"] < 256*1024**2
            for member in members:
                relative = g.relative(member.filename)
                assert str(relative) == member.filename == member.orig_filename
                assert not member.is_dir() and not (member.external_attr & 0x10)
                assert stat.S_IFMT(member.external_attr >> 16) in (0,stat.S_IFREG)
                assert member.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
                assert not (member.flag_bits & 1), "encrypted original artifact is unsupported"
                assert 0 <= member.file_size < 64*1024**2
                assert 0 <= member.compress_size <= spec["bytes"] and member.header_offset >= 0
            assert archive.testzip() is None, "original ZIP CRC check failed"
            for member in members:
                data = archive.read(member)
                assert len(data) == member.file_size
                bodies[member.filename] = data
    else:
        assert style in ("support92","automatic95")
        with tarfile.open(path,"r:gz") as tar:
            members = tar.getmembers()
            assert len(members) == len({m.name for m in members}) == spec["member_count"]
            assert sum(m.size for m in members) < 256*1024**2
            for member in members:
                g.relative(member.name)
                assert member.isfile() and member.size < 64*1024**2
                bodies[member.name] = tar.extractfile(member).read()
    manifest_data = bodies[spec["manifest_member"]]
    assert g.sha(manifest_data) == spec["manifest_sha256"]
    manifest = json.loads(manifest_data)
    if "manifest_file" in spec:
        local = g.HERE/g.relative(spec["manifest_file"])
        assert local.read_bytes() == manifest_data
        if spec.get("manifest_git_blob"):
            assert g.git("rev-parse","HEAD:"+str(local.relative_to(g.ROOT))).decode().strip() == spec["manifest_git_blob"]
    pins = manifest if style == "support92" else manifest["files"]
    assert len(pins) == spec["pinned_member_count"]
    assert set(bodies) == set(pins)|{spec["manifest_member"]}
    for name,pin in pins.items():
        g.relative(name)
        if isinstance(pin,str):
            assert g.sha(bodies[name]) == pin,name
        else:
            assert len(bodies[name]) == pin["bytes"] and g.sha(bodies[name]) == pin["sha256"],name
    g.put(g.EVIDENCE/"original-inputs"/path.name,path.read_bytes())
    g.put(g.EVIDENCE/("original-"+label)/spec["manifest_member"],manifest_data)
    for name,data in bodies.items():
        if name.endswith((".json",".log",".txt")) and not name.startswith(("actual-files/","lean/","actual-target-files/")):
            g.put(g.EVIDENCE/("original-"+label)/g.relative(name),data)
    g.record(label+"-archive-intake.json",{"status":"ALL_ORIGINAL_MEMBERS_VERIFIED",
        "bytes":spec["bytes"],"sha256":spec["sha256"],"members":len(bodies),
        "pinned_members":len(pins),"new_native_processes":0})
    return bodies

def canonical_report(g, bodies, spec, module_count, endpoint_count):
    raw = bodies[spec["report_member"]]
    assert g.sha(raw) == spec["report_sha256"]
    r = json.loads(raw)
    assert r["status"] == "passed" and r["errors"] == []
    assert r["source_commit"] == spec["source_commit"] and r["toolchain"] == TOOLCHAIN
    assert r["verification_script_sha256"] == g.VERIFIER_SHA
    assert r["verification_support_sha256"]["lean_source.py"] == SUPPORT_VERIFIER
    for phase in r["phases"].values(): assert phase["status"] == "passed"
    replay = r["phases"]["kernel_replay"]
    assert replay["module_count"] == replay["requested_replay_count"] == module_count
    assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
    assert replay["errors"] == []
    assert r["phases"]["axioms"]["endpoint_entries_checked"] == endpoint_count
    assert r["phases"]["build"]["returncode"] == 0
    assert r["phases"]["build"]["selected_module_count"] == module_count
    observed = {}
    for audit in r["endpoint_audits"].values():
        for name,axioms in audit["observed_axioms"].items():
            assert name not in observed and set(axioms) <= g.ALLOWED
            observed[name] = axioms
    assert len(observed) == endpoint_count
    return r,observed

def restore_module(g, item, bodies, accepted_key, axioms):
    module = item["module"]
    for role,suffix in (("source",".lean"),("object",".olean")):
        raw = bodies[item[role+"_member"]]
        assert len(raw) == item[role+"_bytes"] and g.sha(raw) == item[role+"_sha256"]
        dest = g.CONTEXT/g.module_path(module,suffix)
        g.put(dest,raw);dest.chmod(0o444)
    source = bodies[item["source_member"]].decode()
    assert [line.strip()[7:] for line in source.splitlines() if line.strip().startswith("import ")] == item["imports"]
    obj = bodies[item["object_member"]]
    trace = bodies[item["trace_member"]]
    assert len(trace) == item["trace_bytes"] and g.sha(trace) == item["trace_sha256"]
    assert accepted_key == item["original_replay_key"] == g.sha(TOOLCHAIN.encode()+obj+trace)
    assert set(axioms) == set(item["endpoints"])
    assert all(set(values) <= g.ALLOWED for values in axioms.values())
    g.put(g.EVIDENCE/"original-import-traces"/(module+".trace"),trace)
    g.record("reused-imports/"+module+".json",{"status":"REUSED_ORIGINAL_ACCEPTED_OBJECT",
        "module":module,"original_source_commit":item["source_commit"],
        "source_sha256":item["source_sha256"],"object_sha256":item["object_sha256"],
        "original_trace_sha256":item["trace_sha256"],"original_replay_key":accepted_key,
        "endpoints":item["endpoints"],"observed_axioms":axioms,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "lake_trace_restored_to_context":False,"ledger_written":False})

def restore_known(g, x):
    support_spec = x["archives"]["support92"]
    b = read_archive(g,"support92",support_spec,"support92")
    report,observed = canonical_report(g,b,support_spec,4,11)
    a = json.loads(b[support_spec["receipt_member"]])
    assert a["status"] == "passed" and a["source_commit"] == support_spec["source_commit"]
    assert a["target_keys"] == report["phases"]["kernel_replay"]["accepted_module_keys"]
    assert a["axioms"] == observed
    ledger = json.loads(b[support_spec["ledger_member"]])
    f9 = json.loads(b["incoming-acceptance.json"])
    assert b["incoming-acceptance.json"] == (g.EVIDENCE/"original92/acceptance.json").read_bytes()
    original_report = json.loads((g.EVIDENCE/"original92/verification.json").read_text())
    assert original_report["status"] == "passed" and original_report["toolchain"] == TOOLCHAIN
    assert f9["status"] == "passed" and f9["source_commit"] == original_report["source_commit"]
    assert original_report["phases"]["kernel_replay"]["accepted_module_keys"][KNOWN[0]] == f9["target_key"]
    for module in (g.FOUNDATION,g.PREFIX):
        for role,suffix in (("source",".lean"),("object",".olean")):
            tail = str(g.module_path(module,suffix))
            member = "actual-files/lean/"+tail if role == "source" else "actual-files/lean/.lake/build/lib/lean/"+tail
            assert b[member] == (g.CONTEXT/g.module_path(module,suffix)).read_bytes(), "original dependency object variants cannot be mixed"
    selected = {}
    for item in x["known_accepted_modules"][:3]:
        module = item["module"]
        if module == KNOWN[0]:
            key = f9["target_key"]
            axioms = f9["axioms"]
            assert f9["source_sha256"] == item["source_sha256"]
        else:
            key = a["target_keys"][module]
            axioms = {e:observed[e] for e in item["endpoints"]}
            assert report["source_modules_sha256"][module] == a["source_modules_sha256"][module] == item["source_sha256"]
        assert ledger[module] == key
        restore_module(g,item,b,key,axioms)
        selected[module] = item
    auto_spec = x["archives"]["automatic95"]
    b = read_archive(g,"automatic95",auto_spec,"automatic95")
    report,observed = canonical_report(g,b,auto_spec,1,6)
    a = json.loads(b[auto_spec["receipt_member"]])
    item = x["known_accepted_modules"][3];module = item["module"]
    assert a["status"] == "PASS" and a["source_commit"] == auto_spec["source_commit"]
    assert a["canonical_report_sha256"] == auto_spec["report_sha256"]
    assert a["observed_axioms"] == observed and a["endpoints"] == item["endpoints"]
    binding = a["bindings"][module]
    for role in ("source","object","trace"):
        assert binding[role+"_sha256"] == item[role+"_sha256"]
    key = binding["actual_replay_key"]
    assert report["phases"]["kernel_replay"]["accepted_module_keys"][module] == key
    assert json.loads(b[auto_spec["ledger_member"]])[module] == key
    audit = json.loads(b["imported-audit.json"])
    assert audit["returncode"] == 0 and "-DwarningAsError=true" in audit["command"]
    assert audit["source_sha256"] == g.sha(b["ImportedAudit.lean.txt"])
    assert g.observed_axioms(b["imported-audit.stdout.log"].decode()) == {k:sorted(v) for k,v in observed.items()}
    assert b["imported-audit.stderr.log"] == b""
    imports = json.loads(b["accepted-imports.json"])
    assert imports["status"] == "PASS" and imports["native_processes_started"] == 0
    assert imports["ledger_generated"] is False
    for dep in (g.FOUNDATION,g.PREFIX,KNOWN[0]):
        for role,suffix in (("source",".lean"),("object",".olean")):
            tail = str(g.module_path(dep,suffix))
            member = "lean/"+tail if role == "source" else "lean/.lake/build/lib/lean/"+tail
            assert g.file_binding(g.CONTEXT/g.module_path(dep,suffix)) == imports["files"][member]
    restore_module(g,item,b,key,observed)
    selected[module] = item
    assert len(selected) == 4
    return selected

def restore_classifier(g, x, old):
    c = x["classifier"]
    b = read_archive(g,"classifier5",c["archive"],"classifier5")
    for member,key in ((c["receipt_member"],"receipt_sha256"),
                       (c["context_member"],"context_sha256"),
                       (c["actual_run_member"],"actual_run_sha256")):
        assert g.sha(b[member]) == c[key]
    receipt = json.loads(b[c["receipt_member"]])
    previous = json.loads(b[c["context_member"]])
    run = json.loads(b[c["actual_run_member"]])
    assert receipt["status"] == "STANDALONE_ACCEPTED_ALL_THREE"
    assert receipt["source_commit"] == run["source_commit"] == c["source_commit"]
    assert int(run["github_run_id"]) == c["run_id"] and int(run["github_run_attempt"]) == 1
    assert run["full_cohort_acceptance_present"] is True
    assert receipt["endpoint_count"] == receipt["explicit_imported_types"] == 5
    assert receipt["strict_compilations"] == receipt["official_same_object_replays"] == 3
    assert receipt["native_processes"] == 9 and receipt["old_source_object_files_unchanged"] == 372
    assert receipt["old_module_builds"] == receipt["old_module_replays"] == receipt["new_tool_builds"] == 0
    assert receipt["canonical_verifier_invoked"] is False and receipt["canonical_replay_ledger_used"] is False
    assert receipt["new_trace_files"] == receipt["new_ledger_entries"] == 0
    assert receipt["dependency_context_sha256"] == c["context_sha256"]
    assert set(receipt["modules"]) == set(CLASSIFIER)
    assert previous["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT"
    assert previous["head"] == c["source_commit"] and previous["old_module_count"] == 186
    assert previous["source_object_files"] == 372
    assert previous["old_builds"] == previous["old_replays"] == previous["new_tool_builds"] == 0
    assert previous["lake_trace_synthesized"] is False and previous["ledger_written"] is False
    assert set(previous["dependencies"]) == set(old)
    assert len(old) == 186
    for module,item in old.items():
        binding = previous["dependencies"][module]
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert binding[role] == g.file_binding(g.CONTEXT/g.module_path(module,suffix)), "classifier185 context object mismatch"
    closure = json.loads(g.CLOSURE.read_text())
    for tool in ("lean","checker"):
        assert previous["toolchain"][tool]["sha256"] == closure["toolchain"][tool]["sha256"]
    assert previous["checker_source_commit"] == closure["runtime"]["checker_commit"]
    prior_scope = json.loads(b["controls/scope.json"])
    assert g.sha(b["controls/scope.json"]) == receipt["scope_sha256"] == previous["scope_sha256"]
    assert [t["module"] for t in prior_scope["targets"]] == CLASSIFIER
    assert [len(t["endpoints"]) for t in prior_scope["targets"]] == [2,2,1]
    expected_sources = {m["module"]:m["source_sha256"] for m in c["modules"]}
    accepted = {}
    receipt_names = set()
    for index,item in enumerate(c["modules"],1):
        module = item["module"]
        raw = b[item["original_standalone_receipt_member"]]
        module_receipt = json.loads(raw)
        assert module_receipt == receipt["modules"][module]
        assert module_receipt["status"] == "STANDALONE_ACCEPTED_MODULE"
        assert module_receipt["source_commit"] == item["accepted_source_commit"] == c["source_commit"]
        assert module_receipt["source_sha256"] == item["source_sha256"]
        assert module_receipt["source_bytes"] == item["source_bytes"]
        assert module_receipt["trace"] is None and module_receipt["canonical_replay_key"] is None
        assert module_receipt["object"] == {"bytes":item["object_bytes"],"sha256":item["object_sha256"]}
        assert module_receipt["endpoints"] == item["endpoints"]
        assert module_receipt["explicit_imported_types"] == len(item["endpoints"])
        assert module_receipt["old_module_builds"] == module_receipt["old_module_replays"] == 0
        assert module_receipt["canonical_verifier_invoked"] is False and module_receipt["ledger_written"] is False
        assert module_receipt["dependency_context_sha256"] == c["context_sha256"]
        assert module_receipt["checker"]["sha256"] == closure["toolchain"]["checker"]["sha256"]
        original = prior_scope["targets"][index-1]
        for field in ("module","source_sha256","source_bytes","source_git_blob",
                      "audit_sha256","audit_bytes","audit_git_blob","imports","endpoints"):
            assert original[field] == item[field], "pending classifier source/audit pin changed: "+field
        audit_member = "actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"
        assert g.sha(b[audit_member]) == item["audit_sha256"] and len(b[audit_member]) == item["audit_bytes"]
        assert len(re.findall(r"(?m)^example\b",b[audit_member].decode())) == len(item["endpoints"])
        stages = module_receipt["stage_receipts"]
        assert [s["name"] for s in stages] == [str(index).zfill(2)+"-"+k for k in ("compile","replay","audit")]
        objpin = module_receipt["object"]
        for stage in stages:
            assert stage["status"] == "PASS" and stage["name"] not in receipt_names
            receipt_names.add(stage["name"])
            raw_stage = b["stages/"+stage["name"]+".json"]
            assert g.sha(raw_stage) == stage["sha256"]
            r = json.loads(raw_stage)
            expected_kind = stage["name"].split("-",1)[1]
            assert r["kind"] == expected_kind
            assert r["status"] == "PASS" and r["returncode"] == 0
            assert r["module"] == module and r["warning_seen"] is False
            assert r["timed_out"] is False and r["interrupted"] is False and r["failure"] is None
            assert r["source_hashes_before"] == r["source_hashes_after"] == expected_sources
            assert r["dependency_context_sha256"] == c["context_sha256"]
            assert r["object_hashes_after"][module] == objpin
            for dep in item["imports"]:
                expected = previous["dependencies"][dep]["object"] if dep in old else accepted[dep]["object"]
                assert r["direct_dependency_bindings"][dep] == expected
            assert set(r["direct_dependency_bindings"]) == set(item["imports"])
            log = b["logs/"+stage["name"]+".log"]
            assert g.sha(log) == r["log_sha256"]
            command = r["command"]
            expected_tool = "checker" if expected_kind == "replay" else "lean"
            assert isinstance(command,list) and command
            assert command[0] == previous["toolchain"][expected_tool]["path"]
            if r["kind"] == "replay":
                assert command[-2:] == ["-v",module]
                assert r["object_hashes_before"] == r["object_hashes_after"]
            else:
                assert all(flag in command for flag in g.FLAGS)
                observed = g.observed_axioms(log.decode())
                assert observed == module_receipt["observed_axioms"]
                assert set(observed) == set(item["endpoints"])
                if r["kind"] == "compile":
                    assert r["object_hashes_before"][module] is None
                    assert command[-3:] == ["-o",str(g.module_path(module,".olean")),
                                              str(g.module_path(module,".lean"))]
                else:
                    assert r["kind"] == "audit"
                    assert command[-1] == "ImportedAudit"+str(index)+".lean"
                    assert r["object_hashes_before"] == r["object_hashes_after"]
            for other in CLASSIFIER:
                if other != module or r["kind"] != "compile":
                    assert r["object_hashes_before"][other] == r["object_hashes_after"][other]
        for role,suffix in (("source",".lean"),("object",".olean")):
            body = b[item["original_"+role+"_member"]]
            assert len(body) == item[role+"_bytes"] and g.sha(body) == item[role+"_sha256"]
            dest = g.CONTEXT/g.module_path(module,suffix)
            g.put(dest,body);dest.chmod(0o444)
        body = b[item["original_source_member"]].decode()
        assert [line.strip()[7:] for line in body.splitlines() if line.strip().startswith("import ")] == item["imports"]
        assert not any(name.endswith(str(g.module_path(module,".trace"))) for name in b)
        accepted[module] = module_receipt
        g.record("reused-imports/"+module+".json",{"status":"REUSED_ORIGINAL_STANDALONE_ACCEPTANCE",
            "module":module,"source_commit":c["source_commit"],"original_run_id":c["run_id"],
            "original_archive_sha256":c["archive"]["sha256"],"original_module_receipt_sha256":g.sha(raw),
            "source_sha256":item["source_sha256"],"object":objpin,"trace":None,"canonical_replay_key":None,
            "new_compilations":0,"new_replays":0,"new_mathematical_credit":0})
    assert len(receipt_names) == 9 and len(accepted) == 3
    return {item["module"]:item for item in c["modules"]}

def restore(g, scope, old):
    x = require_ready(g,scope)
    assert len(old) == 186
    classifier = restore_classifier(g,x,old)
    known = restore_known(g,x)
    additions = {**known,**classifier}
    assert len(additions) == 7 and not set(additions)&set(old)
    graph = {**old,**additions,**{t["module"]:t for t in scope["targets"]}}
    seen = set()
    def visit(module):
        if module in {"Init","Std"} or module in seen: return
        assert module in graph, "missing original import: "+module
        seen.add(module)
        for dep in graph[module]["imports"]: visit(dep)
    for target in scope["targets"]: visit(target["module"])
    assert seen == set(graph) and len(graph) == 196
    g.record("extended-import-closure.json",{"status":"EXACT_ORIGINAL_193_IMPORT_CONTEXT",
        "old_modules":193,"old_source_object_files":386,"additional_known":KNOWN,
        "additional_classifier":CLASSIFIER,"new_modules":[t["module"] for t in scope["targets"]],
        "all_imports_reachable":True,"new_compilations_of_imports":0,"new_replays_of_imports":0,
        "original_lake_traces_kept_as_evidence_only":True,"ledger_written":False})
    return additions
