"""Restore original accepted193 imports plus accepted Head117 和 consumer8 objects."""
from pathlib import Path
import hashlib, importlib.util, io, json, re, stat, zipfile

CONSUMER8 = [
 "P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations",
 "P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations"]
HEAD117 = "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
BASE_ADAPTER_SHA = "c23bf5c2b835c06907dd48c8144677a54b783e2e851c57f21da50d54a58168f0"

def config(g):
    return json.loads((g.HERE/"NEXT_IMPORTS.json").read_text())

def original_adapter(g, x):
    p = g.HERE/g.relative(x["original_adapter"]["file"])
    g.check(p, BASE_ADAPTER_SHA, 23720)
    assert x["original_adapter"]["sha256"] == BASE_ADAPTER_SHA
    assert g.git("rev-parse","HEAD:"+str(p.relative_to(g.ROOT))).decode().strip() == x["original_adapter"]["git_blob"]
    spec = importlib.util.spec_from_file_location("r95_original_consumer8_adapter", p)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def original_scope(g, x):
    pin = x["original193_scope"]
    path = g.HERE/g.relative(pin["file"])
    g.check(path, pin["sha256"])
    assert g.git("rev-parse","HEAD:"+str(path.relative_to(g.ROOT))).decode().strip() == pin["git_blob"]
    return json.loads(path.read_text())

def require_ready(g, scope):
    x = config(g)
    assert x["status"] == "FROZEN", "BLOCKED: original consumer8 acceptance is not yet pinned"
    assert (x["final_old_module_count"],x["final_old_source_object_files"]) == (197,394)
    for name in ("old_builds","old_replays","new_mathematical_credit_for_imports","new_trace_files","new_ledger_entries"):
        assert x[name] == 0
    base = original_adapter(g,x)
    base.require_ready(g,original_scope(g,x))
    for label,modules,count,endpoints,old_count in (
        ("head117",[HEAD117],1,3,2),("consumer8",CONSUMER8,3,8,193)):
        c = x[label]
        assert c["status"] == "ACTUAL_STANDALONE_ACCEPTED"
        assert [m["module"] for m in c["modules"]] == modules
        assert (c["module_count"],c["endpoint_count"],c["old_module_count"]) == (count,endpoints,old_count)
        assert isinstance(c["run_id"],int) and c["run_id"] > 0
        for key in ("source_commit","evidence_commit","root_acceptance_commit"):
            assert g.is_hex(c[key],40), "BLOCKED: genuine original acceptance commit is absent"
        for key in ("receipt_sha256","context_sha256","actual_run_sha256","scope_sha256"):
            assert g.is_hex(c[key],64)
        a = c["archive"]
        assert a["format"] == "zip" and isinstance(a["artifact_id"],int)
        if a.get("file") is not None:
            g.relative(a["file"])
        else:
            assert isinstance(a.get("chunks"),list) and a["chunks"], "BLOCKED: original ZIP bytes are absent"
            for chunk in a["chunks"]:
                g.relative(chunk["file"])
                assert g.is_hex(chunk["git_blob"],40) and g.is_hex(chunk["sha256"],64)
        assert g.is_hex(a["git_blob"],40) and g.is_hex(a["sha256"],64)
        assert isinstance(a["bytes"],int) and a["bytes"] > 0
        assert isinstance(a["uncompressed_bytes"],int) and a["uncompressed_bytes"] > 0
        assert a["pinned_member_count"] == a["member_count"]-1
        assert g.is_hex(a["manifest_sha256"],64)
        for m in c["modules"]:
            assert m["status"] == "ACTUAL_STANDALONE_ACCEPTED"
            assert g.is_hex(m["source_origin_commit"],40)
            for key in ("source_git_blob","audit_git_blob"):
                assert g.is_hex(m[key],40)
            for key in ("source_sha256","audit_sha256","object_sha256"):
                assert g.is_hex(m[key],64)
            for key in ("source_bytes","audit_bytes","object_bytes"):
                assert isinstance(m[key],int) and m[key] > 0
            assert isinstance(m["imports"],list) and isinstance(m["endpoints"],list)
            assert m["trace"] is None and m["canonical_replay_key"] is None
    assert x["head117"]["accepted_status"] == "STANDALONE_ACCEPTED_ALL_TARGETS"
    assert x["consumer8"]["accepted_status"] == "STANDALONE_ACCEPTED_ALL_THREE"
    previous = scope["preceding_gate"]
    for a,b in (("completed_run_id","run_id"),("source_commit","source_commit"),("evidence_commit","evidence_commit")):
        assert previous[a] == x["consumer8"][b]
    assert scope["root_control_review"] == "PASS"
    return x

def read_group_archive(g, base, label, spec):
    if spec.get("file") is not None:
        return base.read_archive(g,label,spec,"classifier5")
    pieces = []
    offset = 0
    for ordinal,chunk in enumerate(spec["chunks"]):
        assert chunk["ordinal"] == ordinal and chunk["offset"] == offset
        path = g.HERE/g.relative(chunk["file"])
        g.check(path,chunk["sha256"],chunk["bytes"])
        assert g.git("rev-parse","HEAD:"+str(path.relative_to(g.ROOT))).decode().strip() == chunk["git_blob"]
        data = path.read_bytes()
        pieces.append(data)
        offset += len(data)
    raw = b"".join(pieces)
    assert offset == spec["bytes"] and g.sha(raw) == spec["sha256"]
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == spec["git_blob"]
    bodies = {}
    with zipfile.ZipFile(io.BytesIO(raw),"r") as archive:
        members = archive.infolist()
        assert len(members) == len({m.filename for m in members}) == spec["member_count"]
        assert sum(m.file_size for m in members) == spec["uncompressed_bytes"] < 256*1024**2
        for member in members:
            relative = g.relative(member.filename)
            assert str(relative) == member.filename == member.orig_filename
            assert not member.is_dir() and not (member.external_attr & 0x10)
            assert stat.S_IFMT(member.external_attr >> 16) in (0,stat.S_IFREG)
            assert member.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            assert not (member.flag_bits & 1)
            assert 0 <= member.file_size < 64*1024**2
            assert 0 <= member.compress_size <= spec["bytes"] and member.header_offset >= 0
        assert archive.testzip() is None
        for member in members:
            data = archive.read(member)
            assert len(data) == member.file_size
            bodies[member.filename] = data
    manifest_data = bodies[spec["manifest_member"]]
    assert g.sha(manifest_data) == spec["manifest_sha256"]
    manifest = json.loads(manifest_data)
    pins = manifest["files"]
    assert len(pins) == spec["pinned_member_count"]
    assert set(bodies) == set(pins)|{spec["manifest_member"]}
    for name,pin in pins.items():
        g.relative(name)
        assert len(bodies[name]) == pin["bytes"] and g.sha(bodies[name]) == pin["sha256"],name
    g.put(g.EVIDENCE/"original-inputs"/("original-"+label+"-artifact.zip"),raw)
    for name,data in bodies.items():
        if name.endswith((".json",".log",".txt")) and not name.startswith(("actual-files/","lean/","actual-target-files/")):
            g.put(g.EVIDENCE/("original-"+label)/g.relative(name),data)
    g.record(label+"-archive-intake.json",{
        "status":"ALL_ORIGINAL_MEMBERS_VERIFIED","original_format":"zip",
        "byte_transport":"exact ordered original ZIP chunks",
        "bytes":spec["bytes"],"sha256":spec["sha256"],"git_blob_sha1":spec["git_blob"],
        "members":len(bodies),"pinned_members":len(pins),"new_native_processes":0,
        "archive_repacked":False,"synthetic_tar":False})
    return bodies

def restore_group(g, base, label, c, available, expected_dependencies):
    bodies = read_group_archive(g,base,label,c["archive"])
    for member,key in ((c["receipt_member"],"receipt_sha256"),(c["context_member"],"context_sha256"),(c["actual_run_member"],"actual_run_sha256")):
        assert g.sha(bodies[member]) == c[key]
    receipt = json.loads(bodies[c["receipt_member"]])
    context = json.loads(bodies[c["context_member"]])
    run = json.loads(bodies[c["actual_run_member"]])
    assert receipt["status"] == c["accepted_status"]
    assert receipt["source_commit"] == context["head"] == run["source_commit"] == c["source_commit"]
    assert int(run["github_run_id"]) == c["run_id"] and int(run["github_run_attempt"]) == 1
    assert run["full_cohort_acceptance_present"] is True
    assert run["canonical_verifier_invoked"] is False and run["canonical_ledger_written"] is False
    assert receipt["endpoint_count"] == receipt["explicit_imported_types"] == c["endpoint_count"]
    assert receipt["strict_compilations"] == receipt["official_same_object_replays"] == c["module_count"]
    assert receipt["native_processes"] == 3*c["module_count"]
    assert receipt["old_source_object_files_unchanged"] == 2*c["old_module_count"]
    assert receipt["old_module_builds"] == receipt["old_module_replays"] == receipt["old_mathematical_credit"] == receipt["new_tool_builds"] == 0
    assert receipt["canonical_verifier_invoked"] is False and receipt["canonical_replay_ledger_used"] is False
    assert receipt["new_trace_files"] == receipt["new_ledger_entries"] == 0
    assert receipt["dependency_context_sha256"] == c["context_sha256"]
    assert context["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT"
    assert context["old_module_count"] == c["old_module_count"]
    assert context["source_object_files"] == 2*c["old_module_count"]
    assert context["old_builds"] == context["old_replays"] == context["new_tool_builds"] == 0
    assert context["lake_trace_synthesized"] is False and context["ledger_written"] is False
    assert set(context["dependencies"]) == set(expected_dependencies)
    for module in expected_dependencies:
        assert module in available
        binding = context["dependencies"][module]
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert binding[role] == g.file_binding(g.CONTEXT/g.module_path(module,suffix)), "original import context mismatch: "+module
    closure = json.loads(g.CLOSURE.read_text())
    for tool in ("lean","checker"):
        assert context["toolchain"][tool]["sha256"] == closure["toolchain"][tool]["sha256"]
    assert context["checker_source_commit"] == closure["runtime"]["checker_commit"]
    prior_scope = json.loads(bodies["controls/scope.json"])
    assert g.sha(bodies["controls/scope.json"]) == c["scope_sha256"] == receipt["scope_sha256"] == context["scope_sha256"]
    modules = [m["module"] for m in c["modules"]]
    assert [t["module"] for t in prior_scope["targets"]] == modules
    assert set(receipt["modules"]) == set(modules)
    expected_sources = {m["module"]:m["source_sha256"] for m in c["modules"]}
    restored = {}
    receipt_names = set()
    for index,item in enumerate(c["modules"],1):
        module = item["module"]
        raw = bodies[item["original_standalone_receipt_member"]]
        accepted = json.loads(raw)
        assert accepted == receipt["modules"][module]
        assert accepted["status"] == "STANDALONE_ACCEPTED_MODULE"
        assert accepted["source_commit"] == c["source_commit"]
        assert accepted["original_source_packet_commit"] == item["source_origin_commit"]
        assert accepted["source_sha256"] == item["source_sha256"] and accepted["source_bytes"] == item["source_bytes"]
        assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
        assert accepted["object"] == {"bytes":item["object_bytes"],"sha256":item["object_sha256"]}
        assert accepted["endpoints"] == item["endpoints"]
        assert accepted["explicit_imported_types"] == len(item["endpoints"])
        assert accepted["old_module_builds"] == accepted["old_module_replays"] == accepted["old_mathematical_credit"] == 0
        assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
        assert accepted["dependency_context_sha256"] == c["context_sha256"]
        assert accepted["checker"]["sha256"] == closure["toolchain"]["checker"]["sha256"]
        original = prior_scope["targets"][index-1]
        for field in ("module","source_sha256","source_bytes","source_git_blob","audit_sha256","audit_bytes","audit_git_blob","imports","endpoints"):
            assert original[field] == item[field], "original standalone source/audit pin mismatch: "+field
        audit = bodies["actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"]
        assert len(audit) == item["audit_bytes"] and g.sha(audit) == item["audit_sha256"]
        assert len(re.findall(r"(?m)^example\b",audit.decode())) == len(item["endpoints"])
        stages = accepted["stage_receipts"]
        assert [s["name"] for s in stages] == [str(index).zfill(2)+"-"+k for k in ("compile","replay","audit")]
        for stage in stages:
            assert stage["status"] == "PASS" and stage["name"] not in receipt_names
            receipt_names.add(stage["name"])
            raw_stage = bodies["stages/"+stage["name"]+".json"]
            assert g.sha(raw_stage) == stage["sha256"]
            r = json.loads(raw_stage)
            kind = stage["name"].split("-",1)[1]
            assert r["kind"] == kind and r["module"] == module
            assert r["status"] == "PASS" and r["returncode"] == 0
            assert r["warning_seen"] is False and r["timed_out"] is False and r["interrupted"] is False and r["failure"] is None
            assert r["source_hashes_before"] == r["source_hashes_after"] == expected_sources
            assert r["dependency_context_sha256"] == c["context_sha256"]
            assert r["object_hashes_after"][module] == accepted["object"]
            assert set(r["direct_dependency_bindings"]) == set(item["imports"])
            for dep in item["imports"]:
                wanted = context["dependencies"][dep]["object"] if dep in expected_dependencies else restored[dep]["object"]
                assert r["direct_dependency_bindings"][dep] == wanted
            log = bodies["logs/"+stage["name"]+".log"]
            assert g.sha(log) == r["log_sha256"]
            tool = "checker" if kind == "replay" else "lean"
            assert r["command"][0] == context["toolchain"][tool]["path"]
            if kind == "compile":
                assert r["command"] == [context["toolchain"]["lean"]["path"],*g.FLAGS,"-o",str(g.module_path(module,".olean")),str(g.module_path(module,".lean"))]
                assert r["object_hashes_before"][module] is None
            elif kind == "replay":
                assert r["command"] == [context["toolchain"]["checker"]["path"],"-v",module]
                assert r["object_hashes_before"] == r["object_hashes_after"]
            else:
                assert kind == "audit"
                assert r["command"] == [context["toolchain"]["lean"]["path"],*g.FLAGS,"ImportedAudit"+str(index)+".lean"]
                assert r["object_hashes_before"] == r["object_hashes_after"]
            if kind != "replay":
                observed = g.observed_axioms(log.decode())
                assert observed == accepted["observed_axioms"] and set(observed) == set(item["endpoints"])
            for other in modules:
                if other != module or kind != "compile":
                    assert r["object_hashes_before"][other] == r["object_hashes_after"][other]
        for role,suffix in (("source",".lean"),("object",".olean")):
            body = bodies[item["original_"+role+"_member"]]
            assert len(body) == item[role+"_bytes"] and g.sha(body) == item[role+"_sha256"]
            dest = g.CONTEXT/g.module_path(module,suffix)
            g.put(dest,body);dest.chmod(0o444)
        source = bodies[item["original_source_member"]].decode()
        assert [line.strip()[7:] for line in source.splitlines() if line.strip().startswith("import ")] == item["imports"]
        assert not any(name.endswith(str(g.module_path(module,".trace"))) for name in bodies)
        restored[module] = accepted
        g.record("reused-imports/"+module+".json",{
            "status":"REUSED_ORIGINAL_STANDALONE_ACCEPTANCE","module":module,
            "source_commit":c["source_commit"],"original_run_id":c["run_id"],
            "original_archive_sha256":c["archive"]["sha256"],"original_module_receipt_sha256":g.sha(raw),
            "source_sha256":item["source_sha256"],"object":accepted["object"],
            "trace":None,"canonical_replay_key":None,"new_compilations":0,"new_replays":0,"new_mathematical_credit":0})
    assert len(receipt_names) == 3*c["module_count"] and len(restored) == c["module_count"]
    return {item["module"]:item for item in c["modules"]}

def restore(g, scope, old):
    x = require_ready(g,scope)
    assert len(old) == 186
    base = original_adapter(g,x)
    original_additions = base.restore(g,original_scope(g,x),old)
    original193 = {**old,**original_additions}
    assert len(original193) == 193
    head = restore_group(g,base,"head117",x["head117"],original193,{FOUNDATION,PREFIX})
    consumers = restore_group(g,base,"consumer8",x["consumer8"],{**original193,**head},set(original193))
    additions = {**original_additions,**head,**consumers}
    assert len(additions) == 11 and not set(additions)&set(old)
    graph = {**old,**additions,**{t["module"]:t for t in scope["targets"]}}
    seen = set()
    def visit(module):
        if module in {"Init","Std"} or module in seen: return
        assert module in graph, "missing original import: "+module
        seen.add(module)
        for dep in graph[module]["imports"]: visit(dep)
    for target in scope["targets"]: visit(target["module"])
    assert seen == set(graph) and len(graph) == 200
    g.record("nested7-extended-import-closure.json",{
        "status":"EXACT_ORIGINAL_197_IMPORT_CONTEXT","old_modules":197,
        "old_source_object_files":394,"original193_scope_sha256":x["original193_scope"]["sha256"],
        "additional_standalone_modules":[HEAD117,*CONSUMER8],
        "new_modules":[t["module"] for t in scope["targets"]],
        "all_imports_reachable":True,"new_compilations_of_imports":0,"new_replays_of_imports":0,
        "original_lake_traces_kept_as_evidence_only":True,"ledger_written":False})
    return additions
