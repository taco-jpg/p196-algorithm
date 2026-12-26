#!/usr/bin/env python3
"""Independent Generic3 R1 controller review. Data only; never calls any main/native/network path."""
import argparse
import ast
import base64
from copy import deepcopy
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import types
import sys
sys.dont_write_bytecode = True

CHECKS = []
NEGATIVES = []
INPUT_PINS = {}

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def dump(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def shape(value):
    return {k: value[k] for k in ("bytes", "sha256", "git_blob")}

def display(value):
    if isinstance(value,bytes): return {"exact_byte_pin":pin(value)}
    if isinstance(value,set): return sorted(display(x) for x in value)
    if isinstance(value,(list,tuple)): return [display(x) for x in value]
    if isinstance(value,dict): return {str(k):display(v)for k,v in value.items()}
    return value

def compact(value):
    value=display(value)
    raw = dump(value)
    return value if len(raw) <= 1800 else {"complete_json_value_pin": pin(raw)}

def check(name, condition, evidence=None):
    row = {"name": name, "passed": bool(condition)}
    if evidence is not None:
        row["evidence"] = compact(evidence)
    CHECKS.append(row)
    if not condition:
        raise AssertionError(name)

def eq(name, actual, expected):
    check(name, actual == expected, {"actual": actual, "expected": expected})

def read(path, label):
    raw = Path(path).read_bytes()
    INPUT_PINS[label] = pin(raw)
    return raw

def safe_path(path):
    p = PurePosixPath(path)
    return bool(p.parts) and not p.is_absolute() and all(x not in ("", ".", "..") for x in p.parts) and "\\" not in path and p.as_posix() == path

def git_tree(entries):
    root, records = {}, {}
    for path, item in entries.items():
        check("Safe complete payload path: " + path, safe_path(path))
        parts = path.split("/")
        at = root
        for part in parts[:-1]:
            at = at.setdefault(part, {})
        check("Unique tree leaf: " + path, parts[-1] not in at)
        at[parts[-1]] = item["git_blob"]
    def walk(folder, prefix):
        children = []
        for name, value in folder.items():
            is_tree = isinstance(value, dict)
            sha = walk(value, prefix + name + "/") if is_tree else value
            children.append(((name + ("/" if is_tree else "")).encode(), "40000" if is_tree else "100644", name, sha))
        raw = b"".join((mode + " " + name).encode() + b"\0" + bytes.fromhex(sha)
                       for _, mode, name, sha in sorted(children))
        sha = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        records[prefix.rstrip("/")] = sha
        return sha
    return walk(root, ""), records

def spans(raw):
    text = raw.decode()
    lines = text.splitlines(keepends=True)
    tree = ast.parse(text)
    return {n.name: "".join(lines[n.lineno-1:n.end_lineno]).encode()
            for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}

def top_assignments(raw):
    result = {}
    for n in ast.parse(raw).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name):
            result[n.targets[0].id] = ast.dump(n.value, include_attributes=False)
    return result

def erase_assignments(raw, names):
    text = raw.decode()
    lines = text.splitlines(keepends=True)
    nodes = [n for n in ast.parse(text).body if isinstance(n, ast.Assign) and
             len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in names]
    eq("Exactly approved data assignments", {n.targets[0].id for n in nodes}, set(names))
    for n in sorted(nodes, key=lambda n: n.lineno, reverse=True):
        lines[n.lineno-1:n.end_lineno] = [n.targets[0].id + " = REVIEW_DATA_LITERAL\n"]
    return "".join(lines)

def load_data(name, raw):
    tree = ast.parse(raw, filename=name)
    # No script entry point is invoked. Imported modules and all execution paths remain inert.
    for n in tree.body:
        if isinstance(n, ast.If):
            check("Only inert main guard: " + name, ast.unparse(n.test) == "__name__ == '__main__'")
        else:
            check("Audited top-level form: " + name, isinstance(n, (
                ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign, ast.Expr,
                ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)))
    obj = types.ModuleType("independent_data_" + name.replace(".", "_"))
    obj.__file__ = name
    exec(compile(tree, name, "exec"), obj.__dict__)
    return obj

def apply_recipe(row, old, new):
    eq("Recipe original body pin: " + row["path"], pin(old), row["original"])
    eq("Recipe current body pin: " + row["path"], pin(new), row["current"])
    if row["kind"] == "complete_pinned_body_replacement":
        check("Large replacement is solely source packet", row["path"].endswith("/SOURCE_PACKET.json"))
        return
    eq("Recipe kind: " + row["path"], row["kind"], "exact_forward_inverse_spans")
    a = old.decode()
    for edit in reversed(row["edits"]):
        i = edit["original_offset"]
        eq("Exact forward edit: " + row["path"], a[i:i+len(edit["before"])], edit["before"])
        a = a[:i] + edit["after"] + a[i+len(edit["before"]):]
    eq("Whole forward recipe: " + row["path"], a.encode(), new)
    b = new.decode()
    for edit in reversed(row["edits"]):
        i = edit["current_offset"]
        eq("Exact inverse edit: " + row["path"], b[i:i+len(edit["after"])], edit["after"])
        b = b[:i] + edit["before"] + b[i+len(edit["after"]):]
    eq("Whole inverse recipe: " + row["path"], b.encode(), old)

def decode_saved_log(raw, expected_paths):
    marker = "P196_R91_MIRRORED_PAIRED_TERMINAL_BYTES_V1"
    frames = []
    for line in raw.decode().splitlines():
        m = re.search(re.escape(marker) + r" ([A-Z_]+) (\{.*\})$", line)
        if m:
            frames.append((m[1], json.loads(m[2])))
    eq("One saved-log BEGIN", sum(t == "BEGIN" for t, _ in frames), 1)
    eq("One saved-log END", sum(t == "END" for t, _ in frames), 1)
    files, absent, active = {}, {}, None
    for kind, v in frames:
        if kind == "FILE_BEGIN":
            check("Original unique file begin", active is None and v["path"] not in files and v["path"] not in absent)
            check("Original exact base64 header", v["status"] == "EXACT" and v["encoding"] == "base64" and v["chunk_bytes"] == 32768)
            active = (v, [])
        elif kind == "CHUNK":
            check("Original chunk belongs to open file", active is not None and v["path"] == active[0]["path"])
            h, chunks = active
            eq("Original ordered chunk", v["index"], len(chunks));eq("Original declared chunk count", v["chunks"], h["chunks"])
            b = base64.b64decode(v["data_base64"], validate=True)
            eq("Original chunk length", len(b), v["bytes"]);eq("Original chunk SHA", hashlib.sha256(b).hexdigest(), v["sha256"])
            chunks.append(b)
        elif kind == "FILE_END":
            check("Original file end matches", active is not None and v["path"] == active[0]["path"])
            h, chunks = active
            eq("Original end status", v["status"], "EXACT")
            for k in ("bytes", "sha256", "chunks"):
                eq("Original begin/end " + k, h[k], v[k])
            eq("All original chunks", len(chunks), h["chunks"])
            b = b"".join(chunks)
            eq("Original full member length", len(b), h["bytes"]);eq("Original full member SHA", hashlib.sha256(b).hexdigest(), h["sha256"])
            files[v["path"]] = b
            active = None
        elif kind == "FILE_STATUS":
            check("Original unique absence", active is None and v["path"] not in absent and v["path"] not in files)
            eq("Original absent status", v["status"], "ABSENT");absent[v["path"]] = v
        else:
            check("Recognized original framing", kind in ("BEGIN", "END"))
    check("No unfinished original member", active is None)
    header = next(v for k,v in frames if k == "BEGIN")
    footer = next(v for k,v in frames if k == "END")
    eq("Original63 ordered allowlist", [x["path"] for x in footer["members"]], expected_paths)
    eq("Original32 exact plus31 absent", [len(files),len(absent)],[32,31])
    eq("Original complete disjoint path membership", set(files) | set(absent), set(expected_paths))
    eq("Original inventory SHA", hashlib.sha256(json.dumps(footer["members"],sort_keys=True,separators=(",",":")).encode()).hexdigest(),footer["members_sha256"])
    eq("Original total exact bytes", sum(map(len,files.values())),footer["exported_raw_bytes"])
    check("Exporter makes no native/network/acceptance claim", header["native_processes"] == header["network_calls"] == header["file_writes"] == 0 and header["acceptance_claimed"] is False)
    check("Original console is qualified", footer["complete_original_archive_remains_authoritative"] and footer["omitted_or_absent_files_are_not_claimed_as_exported"])
    for member in footer["members"]:
        if member["status"] == "EXACT":
            b=files[member["path"]];eq("Inventory original member: "+member["path"],[len(b),hashlib.sha256(b).hexdigest()],[member["bytes"],member["sha256"]])
        else:
            eq("Inventory absence: "+member["path"],absent[member["path"]]["status"],member["status"])
    return {"files":files,"absent":absent,"header":header,"footer":footer,"frames":len(frames)}

def main(root, prior_review_path, output):
    proposal_raw = read(root/"frozen/CONTROLLER_PROPOSAL.json","current_proposal")
    base_raw = read(root/"baseline/CONTROLLER_PROPOSAL.json","baseline_proposal")
    eq("Exact current whole proposal",pin(proposal_raw),{"bytes":8375681,"sha256":"3cd799ca4453cffe01cdff68c530db1dc07076d11bc958332258b4d4948662bc","git_blob":"e0be7bfe73ebedf459e952455788462c3851478a"})
    eq("Exact original whole proposal",pin(base_raw),{"bytes":5949534,"sha256":"a4e39ecf6e27a43a64e055b87c92ddce2a299ee6dca90e46e488ed0e17f20033","git_blob":"169b8819819e763d35c0d514681db882dd5ad8a4"})
    p,b = json.loads(proposal_raw),json.loads(base_raw)
    prior_raw = read(prior_review_path,"original_independent_controller_review")
    eq("Original independent review pin",pin(prior_raw),{"bytes":1718625,"sha256":"18089d575c5bcb4fee66f2c237366bf4347fe9bbec9da2a4eccc1a831ebb66bd","git_blob":"7c14422ab2c640a6d29ca738137e41fd08c51cff"})
    prior=json.loads(prior_raw)
    eq("Prior actual complete controller verdict", [prior["check_count"],prior["findings_count"],prior["failure_count"]],[8238,24,0])
    eq("Prior exact payload authority",prior["payload"]["root_tree"] if "root_tree" in prior["payload"] else prior["payload"].get("tree"),b["payload_tree"])
    entries, old_entries = p["files"],b["files"]
    eq("Current491/base434 counts",[len(entries),len(old_entries)],[491,434])
    files={n:d["content"].encode() for n,d in entries.items() if "content" in d}
    old={n:d["content"].encode() for n,d in old_entries.items() if "content" in d}
    for name,item in entries.items():
        eq("Exact regular payload leaf mode: "+name,[item["mode"],item["type"]],["100644","blob"])
        if name in files:
            eq("Every current inline body: "+name,pin(files[name]),shape(item))
        else:
            check("Existing immutable reference only: "+name,name in old_entries)
            eq("Unchanged immutable reference: "+name,item,old_entries[name])
    actual_tree=json.loads(read(root/"inputs/BASELINE_GIT_TREE.json","actual_baseline_git_tree"))
    eq("Actual baseline tree SHA",actual_tree["sha"],b["payload_tree"]);eq("Actual baseline untruncated",actual_tree["truncated"],False)
    remote={r["path"]:r for r in actual_tree["tree"] if r["type"]=="blob"}
    eq("All actual baseline leaves",set(remote),set(old_entries))
    for name,item in old_entries.items():
        eq("Actual original leaf identity: "+name,[remote[name]["sha"],remote[name]["size"],remote[name]["mode"]],[item["git_blob"],item["bytes"],item["mode"]])
        if name in old: eq("Original inline raw bytes: "+name,pin(old[name]),shape(item))
    tree,trees=git_tree(entries)
    eq("Independent full491 tree",tree,"f6ba8d92ed0672bd9b3975efe2d2e1eade261997");eq("Declared tree",p["payload_tree"],tree)
    eq("All158 binary trees",trees,p["trees"]);eq("Declared tree count",p["payload_tree_count"],len(trees))
    manifest=json.loads(files["payload_manifest.json"])
    eq("Complete strict manifest membership",set(manifest["files"])|{"payload_manifest.json"},set(entries))
    eq("Every complete manifest pin",manifest["files"],{n:shape(d)for n,d in sorted(entries.items())if n!="payload_manifest.json"})
    eq("Manifest raw pin",pin(files["payload_manifest.json"]),p["manifest"])
    retention=json.loads(files["r1/BASELINE_RETENTION.json"])
    eq("Retained all434 original entries",set(retention["files"]),set(old_entries))
    for name,item in retention["files"].items():
        eq("Original retained exact identity: "+name,shape(entries[item["retained_path"]]),shape(old_entries[name]))
        eq("Original retention pin: "+name,item["pin"],shape(old_entries[name]))
    changed=[n for n in old_entries if shape(entries[n])!=shape(old_entries[n])]
    expected_changed=["EXPECTED_ACCEPTANCE_CONTEXT.json","PREPARED_CONTROL.json","SOURCE_AUTHORITIES.json","input.json","paired_terminal_gate.py","prepare_paired_terminal.py","source_authority_binding.py","sources/ElevenFiveFourMirroredPairedFirstExit.lean.txt","targets/ElevenFiveFourMirroredPairedFirstExit/ENDPOINTS.json","targets/ElevenFiveFourMirroredPairedFirstExit/SOURCE_PACKET.json","workflow.template.yml","payload_manifest.json"]
    eq("Only twelve baseline paths changed",sorted(changed),sorted(expected_changed))
    eq("No deletion",set(old_entries)-set(entries),set());eq("Exactly57 additions",len(set(entries)-set(old_entries)),57)


    delta=json.loads(files["r1/CONTROLLER_DELTA.json"])
    eq("Exact reversible recipe membership",{x["path"]for x in delta["recipes"]},set(expected_changed)-{"payload_manifest.json"})
    for r in delta["recipes"]:
        eq("Exact archived recipe original",files[r["original_path"]],old[r["path"]])
        apply_recipe(r,old[r["path"]],files[r["path"]])
    current_py=sorted(n for n in entries if n.endswith(".py") and "/" not in n)
    eq("Eleven current Python modules",len(current_py),11)
    altered_py={n for n in current_py if files[n]!=old[n]}
    eq("Only three Python texts differ",altered_py,{"paired_terminal_gate.py","prepare_paired_terminal.py","source_authority_binding.py"})
    eq("Driver full inverse after three data literals",
       erase_assignments(files["paired_terminal_gate.py"],{"BRANCH","SOURCE_AUTHORITIES","BINDING_PINS"}),
       erase_assignments(old["paired_terminal_gate.py"],{"BRANCH","SOURCE_AUTHORITIES","BINDING_PINS"}))
    eq("Preparer full inverse after two data literals",
       erase_assignments(files["prepare_paired_terminal.py"],{"DIRECTORY","BRANCH"}),
       erase_assignments(old["prepare_paired_terminal.py"],{"DIRECTORY","BRANCH"}))
    count_edits=[
      ("len(distinct_reviews) == 3","len(distinct_reviews) == 4"),
      ("Exact four distinct full endpoints and three review records required","Exact four distinct full endpoints and four review records required"),
      ("ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_3_REVIEWS_VALIDATED_NO_NATIVE","ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_4_REVIEWS_VALIDATED_NO_NATIVE"),
      ('"independent_review_record_count": 3','"independent_review_record_count": 4')]
    source_inverse=files["source_authority_binding.py"].decode()
    for before,after in count_edits:
        eq("Unique review-count replacement "+after,source_inverse.count(after),1)
        source_inverse=source_inverse.replace(after,before)
    eq("Source adapter complete exact inverse",source_inverse.encode(),old["source_authority_binding.py"])
    function_records=[]
    for name in current_py:
        ast.parse(files[name],filename=name)
        check("Actual current Python AST "+name,True)
        before,after=spans(old[name]),spans(files[name])
        eq("Complete definition inventory "+name,set(after),set(before))
        if name not in altered_py:
            eq("Protected entire Python "+name,files[name],old[name])
        for f in before:
            if name=="source_authority_binding.py" and f=="validate_sources":
                inverse=after[f].decode()
                for x,y in count_edits: inverse=inverse.replace(y,x)
                eq("Adapter function exact four-literal inverse",inverse.encode(),before[f])
                function_records.append({"file":name,"name":f,"status":"EXACT_FOUR_REVIEW_COUNT_LITERAL_DELTA","original":pin(before[f]),"current":pin(after[f])})
            else:
                eq("Whole preserved function "+name+":"+f,after[f],before[f])
                function_records.append({"file":name,"name":f,"status":"BYTE_IDENTICAL","pin":pin(after[f])})
    start='            records.append(h.run_stage("compile",'
    finish='            axioms = h.parse_axioms'
    native=files["paired_terminal_gate.py"].decode().split(start,1)[1].split(finish,1)[0]
    native=(start+native).encode()
    old_native=old["paired_terminal_gate.py"].decode().split(start,1)[1].split(finish,1)[0]
    eq("Whole686 native command block unchanged",native,(start+old_native).encode());eq("Native block byte count",len(native),686)
    stage=spans(files["successor_gate.py"])["run_stage"]
    eq("Original2118 stage limiter unchanged",stage,spans(old["successor_gate.py"])["run_stage"]);eq("Limiter bytes",len(stage),2118)
    scope={"new_module_count":3,"new_endpoint_count":4,"new_native_processes":9,"old_module_count":5,"old_native_processes":0,"project_import_closure_count":8}
    spec=json.loads(files["input.json"]);oldspec=json.loads(old["input.json"])
    authority=json.loads(files["SOURCE_AUTHORITIES.json"]);oldsourcespec=json.loads(old["SOURCE_AUTHORITIES.json"])
    oldspecification=json.loads(files["ACCEPTED_IMPORTS.json"])
    eq("Exact unchanged3/full4/9/old5/0/8",[p["scope"],b["scope"],spec["scope"]],[scope]*3)
    eq("Unchanged accepted import descriptor entire body",files["ACCEPTED_IMPORTS.json"],old["ACCEPTED_IMPORTS.json"])
    eq("Unchanged accepted import proposal authority",p["accepted_imports"],b["accepted_imports"])
    for k in ("dependencies","runtime","toolchain","checker_commit","accepted_imports","semantic_old_order"):
        eq("Whole inherited input field "+k,spec[k],oldspec[k])
    eq("Current fresh R1 branch",p["branch"],"research/serotine91-mirrored-paired-terminal-r1-verify-20261224")
    eq("Fresh directory",p["directory"],"research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224")
    eq("Expected fresh branch in input",spec["expected_branch"],p["branch"])
    eq("Required actual failure primary",p["required_primary_parent"],"4ed1cab7714d45afd5f2557396f05ce4595de724")
    primary=json.loads(read(root/"inputs/PRIMARY_COMMIT.json","actual_primary_commit"))
    eq("Genuine primary object",primary["sha"],p["required_primary_parent"]);eq("Saved primary object complete",primary,p["primary_commit_evidence"])
    check("Proposal unactivated and Root-only",p["publication"]["candidate"] is None and not p["publication"]["activated"] and p["publication"]["root_only"])
    check("Review metadata outside strict payload",p["publication"]["review_metadata_outside_payload"])
    for k in ("native_execution_by_author","provider_original_acquisition_by_author","ref_mutations_by_author"):
        eq("No author action "+k,p["publication"][k],0)
    for i in (1,2):
        eq("Later whole module input unchanged "+str(i),spec["modules"][i],oldspec["modules"][i])
        eq("Later source authority unchanged "+str(i),authority["modules"][i],oldsourcespec["modules"][i])
    for row in spec["modules"]:
        eq("Full audit unchanged "+row["module"],files[row["audit_path"]],old[row["audit_path"]])
        exact_audit=row["audit_header"]+"\n".join(row["type_examples"])+"\n"+"".join("#print axioms "+n+"\n"for n in row["endpoints"])
        eq("Literal entire full audit "+row["module"],files[row["audit_path"]].decode(),exact_audit)
        eq("All endpoint examples "+row["module"],len(row["endpoints"]),len(row["type_examples"]))
    eq("Full endpoint distribution",[len(r["endpoints"])for r in spec["modules"]],[2,1,1])
    first=authority["modules"][0];firstold=oldsourcespec["modules"][0]
    repair_raw=read(root/"inputs/PAIRED_FIRST_EXIT_R1_SOURCE_PACKET.json","genuine_final_source_packet")
    review_raw=read(root/"inputs/INDEPENDENT_SOURCE_DELTA_REVIEW.json","genuine_independent_delta_review")
    eq("Genuine final359 packet",pin(repair_raw),{"bytes":757048,"sha256":"e8a424760e03ba47d5368e140736ae9a0a7b6540925d2346d7eea971fb0f9555","git_blob":"3599425065f6e3dd800906564569e9830c2bf404"})
    eq("Genuine184+12 report",pin(review_raw),{"bytes":43246,"sha256":"a40a94d667fbf4123ceeb77c636c9a75325352c6519636d35e75abde167ce648","git_blob":"8c04dd1545a4f5128a5dddc78e027f67a2081fed"})
    eq("Current complete packet copied exactly",files[first["packet_file"]],repair_raw)
    eq("Current complete review copied exactly",files[first["reviews"][1]["file"]],review_raw)
    sr=json.loads(review_raw)
    eq("Exact source review status",sr["status"],"PASS_SOURCE_API_DELTA_ONLY_NATIVE_PENDING")
    eq("Source184+12/cardinalities",[sr["checks"],len(sr["results"]),sr["findings_count"],len(sr["findings"])],[184,184,12,12])
    check("Every source check passed",all(x["passed"]is True for x in sr["results"]))
    eq("Current12276 source pin",pin(files[first["source_file"]]),{"bytes":12276,"sha256":"b26ed88f6e74e797771b58c1bdaf33b33b26f0beb03860ab40862f05e59daae0","git_blob":"f576502bf38b08fdad11601b6569ae6722a59d38"})
    eq("Current exact source authority",first["source"],sr["source"]);eq("Current exact audit authority",first["audit"],sr["audit"])
    eq("Only two reported source substitutions",len(sr["exact_two_replacements"]),2)
    source_delta=old[first["source_file"]].decode()
    for edit in sr["exact_two_replacements"]:
        eq("Unique source delta",source_delta.count(edit["before"]),1);source_delta=source_delta.replace(edit["before"],edit["after"])
    eq("Whole source delta binding without reproof",source_delta.encode(),files[first["source_file"]])
    eq("Original independent full review exact",first["reviews"][0]["pin"],sr["prior_independent_source_review"])
    eq("Original report body retained",files[first["reviews"][0]["file"]],old[firstold["reviews"][0]["file"]])
    eq("Historical source authority honestly omitted",first["reviews"][0]["source_pin_pointers"],[])
    eq("Current delta source pointer",first["reviews"][1]["source_pin_pointers"],[["source","sha256"]])
    eq("Original full-review audit pointer retained",first["reviews"][0]["audit_pin_pointers"],firstold["reviews"][0]["audit_pin_pointers"])
    eq("Complete independent prior/delta identities",first["reviews"][1]["identity_fields"]["prior_independent_source_review"],firstold["reviews"][0]["pin"])
    check("Four genuine review identities",len({r["pin"]["git_blob"]for m in authority["modules"]for r in m["reviews"]})==4)
    # Execute only pure source/context data validators; never driver/preparer main.
    mods={n:load_data(n,files[n])for n in ("successor_gate.py","lean_source.py","source_authority_binding.py","accepted_context_binding.py","e17_context_binding.py","accepted_generic_contexts.py","paired_terminal_gate.py","prepare_paired_terminal.py","export_console_evidence.py")}
    engine=mods["successor_gate.py"];policy=mods["lean_source.py"];sa=mods["source_authority_binding.py"];oa=mods["accepted_generic_contexts.py"]
    driver=mods["paired_terminal_gate.py"];preparer=mods["prepare_paired_terminal.py"];exporter=mods["export_console_evidence.py"]
    blocked=[]
    def no_native(*args,**kwargs):
        blocked.append("native_or_runtime");raise RuntimeError("Native/runtime execution forbidden in independent data review")
    engine.run_stage=no_native;engine.validate_runtime=no_native
    eq("Current driver/preparer branch",[driver.BRANCH,preparer.BRANCH],[p["branch"],p["branch"]])
    eq("Current preparer directory",preparer.DIRECTORY,p["directory"])
    eq("Source authority hardcode",driver.BINDING_PINS["source_authorities"],pin(files["SOURCE_AUTHORITIES.json"]))
    eq("Old authority hardcode",driver.BINDING_PINS["accepted_imports"],pin(files["ACCEPTED_IMPORTS.json"]))
    eq("Native process counter before data validation",engine.NATIVE_PROCESSES,0)
    source_receipt=sa.validate_sources(authority,files,spec["modules"],spec["source_origins"],engine,policy)
    context=oa.validate_contexts(oldspecification,{n:files[n]for n in oa.required_files(oldspecification)},engine,mods["accepted_context_binding.py"],mods["e17_context_binding.py"])
    eq("Current genuine review count",source_receipt["independent_review_record_count"],4)
    eq("Actual semantic copied old modules",oa.OLD,["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore","P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet","P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming"])
    eq("Validation-only original batch context",oldspecification["validation_only_modules"],["P196.Direct196Nongrowth.QNineCarryLocalControl","P196.Direct196Nongrowth.ElevenFiveFourMirroredNext","P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming"])


    log_raw=read(root/"inputs/ORIGINAL_JOB.log","already_saved_original_job_log")
    eq("Closed original log exact pin",pin(log_raw),{"bytes":615076,"sha256":"17871fd179ce7ec6152515cbb2b5dd6737132e1f41bebfd4c6ddf3383bf9f0ae","git_blob":"a8f55f3ed9604a8e928d8f0f30f244d1c37b0dd9"})
    original=decode_saved_log(log_raw,[n for n,_ in exporter.ALLOWLIST])
    supplied_decoded=json.loads(read(root/"inputs/ORIGINAL_DECODED.json","author_saved_original_decoded_text"))
    eq("Independent saved-log frame count",original["frames"],supplied_decoded["frame_count"])
    eq("Independent complete original member set",set(original["files"]),set(supplied_decoded["files"]))
    for n,raw in original["files"].items():
        eq("Independent original decoded full bytes: "+n,raw,supplied_decoded["files"][n]["content"].encode())
        eq("Independent original decoded pin: "+n,pin(raw),shape(supplied_decoded["files"][n]))
    eq("Independent31 exact absences",original["absent"],supplied_decoded["statuses"])
    eq("Independent original full footer",original["footer"],supplied_decoded["footer"])
    original_tree=json.loads(read(root/"inputs/ORIGINAL_GIT_TREE.json","actual_original_text_git_tree"))
    check("Actual original text tree untruncated",not original_tree["truncated"])
    original_leaves={r["path"]:r for r in original_tree["tree"]if r["type"]=="blob"}
    eq("All32 actual original text leaves",set(original_leaves),set(original["files"]))
    for n,raw in original["files"].items():
        eq("Actual original Git identity: "+n,[original_leaves[n]["sha"],original_leaves[n]["size"],original_leaves[n]["mode"]],[pin(raw)["git_blob"],len(raw),"100644"])
    failure=json.loads(files["r1/ORIGINAL_FAILURE_BINDING.json"]);eq("Proposal original-failure binding",failure,p["original_failure"])
    eq("Original candidate remains actual v0",failure["candidate"],"3511b6e1ec08306836960ef01bde0dc96c5aabc0")
    eq("Original scope32/31/native1/accepted0",[failure["exact_original_files"],len(failure["absent_members"]),failure["original_native_processes"],failure["original_accepted_modules"]],[32,31,1,0])
    eq("Original closed provider allowance",failure["original_provider_allowance"],{"LOG":"SPENT_AND_CLOSED_BY_ROOT","ZIP":0})
    eq("Complete original absences retained",failure["absent_members"],original["absent"])
    custody_raw=read(root/"inputs/FAILURE_CUSTODY_MANIFEST.json","actual_original_custody_manifest");custody=json.loads(custody_raw)
    eq("Genuine original manifest",pin(custody_raw),failure["manifest"])
    eq("Custody raw body retained",files["history/generic3-original-failure/CUSTODY_MANIFEST.json"],custody_raw)
    eq("Original accepted module count zero",custody["accepted_modules"],0)
    prefix=failure["prefix"]
    for full,want in custody["files"].items():
        check("Original custody path exact prefix",full.startswith(prefix+"/"))
        rel=full[len(prefix)+1:];at="history/generic3-original-failure/"+rel
        eq("Whole retained original custody: "+rel,pin(files[at]),want)
        if rel.startswith("original/"): eq("Retained body independently decoded: "+rel,files[at],original["files"][rel[len("original/"):]])
    eq("Full38 custody files retained",sum(n.startswith("history/generic3-original-failure/")for n in files),38)
    root_failure=json.loads(files["history/generic3-original-failure/ROOT_FAILURE_REPORT.json"])
    eq("Root actual failure report pin",pin(files["history/generic3-original-failure/ROOT_FAILURE_REPORT.json"]),failure["root_report"])
    check("Observed unavailable induction API exact", "unknown constant 'Nat.strong_induction_on'" in root_failure["failed_compile_log"])
    check("Failure has no objects/replay/full audit",root_failure["no_object_no_replay_no_full_audit"])
    eq("Original accepted-prefix empty",root_failure["result"]["accepted_modules"],[])
    root_run="r91-mirrored-paired-terminal-"
    original_control_raw=original["files"][root_run+"prepare/packet/control.json"]
    eq("Original actual control whole55288",pin(original_control_raw),{"bytes":55288,"sha256":"96acf7d57ea6bd7b9a83381c989f150f61db3b27b8d417e1922072203c6a8aac","git_blob":"beedb36414da1d095fca33f52c01db274e3414b8"})
    eq("Original installed control equals reviewed model",original_control_raw,old["PREPARED_CONTROL.json"])
    original_control=json.loads(original_control_raw)
    eq("Original run/prepared semantic controls",json.loads(original["files"][root_run+"run/control.json"]),original_control)
    original_result=json.loads(original["files"][root_run+"run/result.json"])
    eq("Original run one stage only",original_result["native_processes"],1)
    eq("Original aggregate remains FAILED",original_result["status"],"FAILED")
    eq("Original first failure retains no accepted module",original_result["accepted_modules"],[])
    for n in driver.MODULES:
        op=root_run+"run/work/"+n.replace(".","/")+".olean"
        eq("Original target object explicitly absent "+n,original["absent"][op]["status"],"ABSENT")
    compile_rel=root_run+"run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/compile.json"
    compile_receipt=json.loads(original["files"][compile_rel])
    eq("Original failed compile exit1",compile_receipt["exit_code"],1)
    eq("Original failed compile source is old source",compile_receipt["source_sha256"],oldspec["modules"][0]["source_sha256"])
    eq("Original strict limits retained",compile_receipt["limits"],{"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200})
    eq("Original one thread",compile_receipt["LEAN_NUM_THREADS"],"1")
    eq("Original actual compile argv flags",compile_receipt["command"][1:3],["-DwarningAsError=true","-j1"])
    check("Source-local autoImplicit versus actual argv preserved",b"set_option autoImplicit false" in old[first["source_file"]] and "-DautoImplicit=false" not in compile_receipt["command"])
    old_sources=json.loads(read(root/"inputs/OLD_SOURCE_TEXTS.json","five_actual_old_source_texts"))
    eq("Exactly five actual old source bodies",list(old_sources),oldspecification["semantic_order"])
    for n,raw in old_sources.items(): eq("Actual copied supplier source: "+n,pin(raw.encode()),shape(oldspecification["materials"][n]["material"][".lean"]))
    # Independent receipt projection uses genuine descriptors and the validated context.
    # No fake bytes are supplied and no positive old-object copy is claimed.
    expected_copy={
      "schema":"p196-generic-three-five-accepted-copy-receipt-v1",
      "status":"EXACT_FIVE_ACCEPTED_SOURCE_OBJECT_IMPORTS_COPIED_NO_NATIVE",
      "semantic_old_modules":oa.OLD,"copied_file_count":11,
      "files":[{"module":name,"suffix":suffix,**shape(desc)}for name in oa.OLD for suffix,desc in oldspecification["materials"][name]["material"].items()],
      "suffix_root_admission":oa.ROOT_ADMISSION,
      "e17_root_admission":context["e17_context"]["accepted_import"]["root_admission"],
      "e17_later_custody_binding":context["e17_context"]["accepted_import"]["later_root_custody_binding"],
      "native_processes":0,"dependency_compilations":0,"dependency_replays":0,"provider_original_requests":0}
    eq("Unchanged actual original context receipt",dump(context),original["files"][root_run+"prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json"])
    eq("Independent copy-descriptor projection equals actual original receipt",dump(expected_copy),original["files"][root_run+"prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"])
    old_sa=load_data("original_source_authority_binding.py",old["source_authority_binding.py"])
    original_source_receipt=old_sa.validate_sources(oldsourcespec,old,oldspec["modules"],oldspec["source_origins"],engine,policy)
    eq("Original source-review receipt exact",dump(original_source_receipt),original["files"][root_run+"prepare/packet/provenance/SOURCE_VALIDATION.json"])
    code_names=("paired_terminal_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","accepted_generic_contexts.py","e17_context_binding.py")
    def model(raws,inp,src_authority,source_valid):
        staged,text={},{}
        def put(path,raw=None,descriptor=None):
            check("Unique independently staged path "+path,path not in staged)
            check("Safe independently staged path "+path,safe_path(path))
            if raw is not None: descriptor=pin(raw);text[path]=raw
            staged[path]={k:descriptor[k]for k in("bytes","sha256")}
        for name in code_names: put(name,raws[name])
        all_sources={}
        for name in oldspecification["semantic_order"]:
            all_sources[name]=old_sources[name].encode()
            for suffix,desc in oldspecification["materials"][name]["material"].items():
                put("work/"+name.replace(".","/")+suffix,all_sources[name]if suffix==".lean"else None,desc)
        for row in inp["modules"]:
            short=row["module"].split(".")[-1];raw=raws["sources/"+short+".lean.txt"]
            put("work/"+row["module"].replace(".","/")+".lean",raw)
            put(row["audit_path"],raws[row["audit_path"]]);all_sources[row["module"]]=raw
        for name in sorted(sa.required_files(src_authority)):
            if not name.startswith(("sources/","audits/")):put("provenance/"+name,raws[name])
        for name in sorted(oa.required_files(oldspecification)):put("provenance/"+name,raws[name])
        for name in("input.json","ACCEPTED_IMPORTS.json"):put("provenance/"+name,raws[name])
        put("provenance/ACCEPTED_CONTEXT_VALIDATION.json",dump(context))
        put("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",dump(expected_copy))
        put("provenance/SOURCE_VALIDATION.json",dump(source_valid))
        available=set(oa.OLD)
        for row in inp["modules"]:
            actual_imports=policy.imports(all_sources[row["module"]].decode())
            eq("Actual target literal imports "+row["module"],actual_imports,row["imports"])
            check("No forward project dependency "+row["module"],set(x for x in actual_imports if x.startswith("P196."))<=available)
            available.add(row["module"])
        todo=list(driver.MODULES);closure=set()
        while todo:
            name=todo.pop()
            if name in closure:continue
            check("All actual project sources available",name in all_sources)
            closure.add(name);todo.extend(x for x in policy.imports(all_sources[name].decode())if x.startswith("P196."))
        eq("Whole actual import closure",closure,set(driver.MODULES)|set(oa.OLD))
        eq("Exact closure size",len(closure),8)
        # Python's Path ordering compares components, not flattened strings.
        ordered={n:staged[n]for n in sorted(staged,key=lambda n:PurePosixPath(n).parts)}
        eq("Independent component order equals actual Python Path order",list(ordered),[x.as_posix()for x in sorted(Path(n)for n in staged)])
        ctl=dict(schema="p196-r91-mirrored-paired-terminal-control-v1",status=inp["status"],
          modules=inp["modules"],dependencies=inp["dependencies"],accepted_imports=inp["accepted_imports"],
          source_authorities=inp["source_authorities"],toolchain=inp["toolchain"],checker_commit=inp["checker_commit"],
          runtime=inp["runtime"],source_origins=inp["source_origins"],dependency_compilations=0,dependency_replays=0,files=ordered)
        return dump(ctl),ordered,text,sorted(closure)
    old_control,old_prepared,_,_=model(old,oldspec,oldsourcespec,original_source_receipt)
    current_control,prepared,texts,closure=model(files,spec,authority,source_receipt)
    eq("Independent original model exact actual bytes",old_control,original_control_raw)
    eq("Independent current expected control bytes",current_control,files["PREPARED_CONTROL.json"])
    eq("Independent current control pin",pin(current_control),p["prepared_control"])
    eq("Current95 versus original94 staged files",[len(prepared),len(old_prepared)],[95,94])
    eq("Control is excluded from its own member map","control.json" in prepared,False)
    eq("No staged validation-only binary objects",sorted(n for n in prepared if n.endswith((".olean",".trace"))),sorted("work/"+name.replace(".","/")+suffix for name in oa.OLD for suffix in oldspecification["materials"][name]["material"]if suffix!=".lean"))
    eq("Precisely six old binary descriptors with no bodies",len(set(prepared)-set(texts)),6)
    for path in set(prepared)-set(texts):check("Unstaged body belongs only to old binary descriptor",path.endswith((".olean",".trace")))


    def reject(label,action):
        try:action()
        except (ValueError,KeyError,AssertionError,TypeError) as error:
            NEGATIVES.append({"case":label,"rejected":True,"exception":type(error).__name__,"message":str(error)})
        else:raise AssertionError("Required rejection did not occur: "+label)
    def validate(rows=None,src=None,payload=None,origins=None):
        return sa.validate_sources(authority if src is None else src,files if payload is None else payload,
           spec["modules"]if rows is None else rows,spec["source_origins"]if origins is None else origins,engine,policy)
    for label,path in [
        ("missing current184 review",first["reviews"][1]["file"]),("missing original225 review",first["reviews"][0]["file"]),
        ("missing full current359 source packet",first["packet_file"]),("missing current full source",first["source_file"]),
        ("missing current full audit",first["audit_file"])]:
        altered=dict(files);del altered[path];reject(label,lambda a=altered:validate(payload=a))
    for label,path in [
        ("changed current source byte",first["source_file"]),("truncated full audit",first["audit_file"]),
        ("changed genuine delta review bytes",first["reviews"][1]["file"]),("changed current metadata bytes",first["metadata_file"])]:
        altered=dict(files);altered[path]=altered[path][:-1];reject(label,lambda a=altered:validate(payload=a))
    rows=deepcopy(spec["modules"]);rows[0]=deepcopy(oldspec["modules"][0]);reject("stale original source row",lambda:validate(rows=rows))
    def review_mutation(label,mutator):
        changed_spec=deepcopy(authority);changed_review=deepcopy(sr);mutator(changed_review)
        raw=dump(changed_review);payload=dict(files);payload[first["reviews"][1]["file"]]=raw
        changed_spec["modules"][0]["reviews"][1]["pin"]=pin(raw)
        payload["SOURCE_AUTHORITIES.json"]=dump(changed_spec)
        reject(label,lambda:validate(src=changed_spec,payload=payload))
    review_mutation("failing verdict with rebound byte pin",lambda r:r.update(status="FAIL"))
    review_mutation("wrong independent reviewer with rebound byte pin",lambda r:r.update(reviewer="source-author"))
    review_mutation("failed executed check with rebound byte pin",lambda r:r["results"][0].update(passed=False))
    review_mutation("wrong current source pin with rebound byte pin",lambda r:r["source"].update(sha256="0"*64))
    review_mutation("wrong original review binding with rebound byte pin",lambda r:r["prior_independent_source_review"].update(git_blob="0"*40))
    no_current=deepcopy(authority);no_current["modules"][0]["reviews"][1]["source_pin_pointers"]=[]
    payload=dict(files);payload["SOURCE_AUTHORITIES.json"]=dump(no_current)
    reject("no authority binds repaired source",lambda:validate(src=no_current,payload=payload))
    bad_end=deepcopy(authority);bad_end["endpoint_counts"]=[1,1,1]
    payload=dict(files);payload["SOURCE_AUTHORITIES.json"]=dump(bad_end)
    reject("weakened full endpoint count",lambda:validate(src=bad_end,payload=payload))
    accepted_payload={n:files[n]for n in oa.required_files(oldspecification)}
    missing=dict(accepted_payload);del missing[oldspecification["suffix_context_file"]]
    reject("missing original accepted suffix context",lambda:oa.validate_contexts(oldspecification,missing,engine,mods["accepted_context_binding.py"],mods["e17_context_binding.py"]))
    bad_old=deepcopy(oldspecification);bad_old["semantic_order"]=list(reversed(bad_old["semantic_order"]))
    reject("reordered old semantic scope",lambda:oa.validate_contexts(bad_old,accepted_payload,engine,mods["accepted_context_binding.py"],mods["e17_context_binding.py"]))
    reject("absent actual old material",lambda:oa.make_copy_receipt(oldspecification,context,{}))
    fake={name:{suffix:b"not an accepted object"for suffix in oldspecification["materials"][name]["material"]}for name in oa.OLD}
    reject("wrong synthetic old material rejected",lambda:oa.make_copy_receipt(oldspecification,context,fake))
    for path in("../x","/absolute","x\\y","a/../b"):
        reject("unsafe path "+path,lambda x=path:preparer.safe(x))
    eq("Meaningful negative case count",len(NEGATIVES),25)
    eq("Native process counter after data review",engine.NATIVE_PROCESSES,0);eq("No attempted native/runtime calls",blocked,[])
    workflow=p["workflow"]["content"].encode()
    eq("Exact rendered workflow pin",pin(workflow),shape(p["workflow"]))
    expected_workflow=files["workflow.template.yml"].decode().replace("__PAYLOAD_MANIFEST_SHA256__",p["manifest"]["sha256"]).replace("__PREPARED_CONTROL_SHA256__",p["prepared_control"]["sha256"]).encode()
    eq("Exact installed rendered hashes",workflow,expected_workflow)
    old_template=old["workflow.template.yml"].decode()
    for before,after in [
      ("name: Serotine91 Mirrored Paired Terminal Three Full4","name: Serotine91 Mirrored Paired Terminal Three R1 Full4"),
      (b["branch"],p["branch"]),(b["directory"],p["directory"]),(b["workflow"]["path"],p["workflow"]["path"])]:
        check("Exact original workflow substitution exists",before in old_template);old_template=old_template.replace(before,after)
    eq("Whole workflow template narrow inverse",old_template.encode(),files["workflow.template.yml"])
    wf=workflow.decode()
    for label,text in [
      ("Explicit bash pipeline failure semantics","defaults:\n  run:\n    shell: bash"),
      ("Read-only repository/actions permissions","permissions:\n  contents: read\n  actions: read"),
      ("Unchanged210 minute outer limit","timeout-minutes: 210"),
      ("Unchanged original runtime artifact","actions/artifacts/17786433755/zip"),
      ("No stored checkout credentials","persist-credentials: false"),
      ("Same narrow runtime directory","sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown \"$USER\" /workspace/scratch/ffba608bf883"),
      ("Preserve failures and every outcome","if: always()"),
      ("Pinned artifact upload","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")]:
        check(label,text in wf)
    eq("Three always preservation steps",wf.count("if: always()"),3)
    check("No acceptance/ref/main publication action in workflow",not re.search(r"git\s+push|gh\s+api.*refs|contents:\s*write",wf))
    eq("Current workflow scoped trigger path",p["workflow"]["path"],".github/workflows/serotine91-mirrored-paired-terminal-r1.yml")
    eq("Unchanged console exporter entire body",files["export_console_evidence.py"],old["export_console_evidence.py"])
    eq("Unchanged outcomes writer entire body",files["save_job_outcomes.py"],old["save_job_outcomes.py"])
    eq("Unchanged exporter bounds",[exporter.CHUNK_BYTES,exporter.MAX_TOTAL_RAW_BYTES,exporter.MAX_CONSOLE_BYTES],[32768,25165824,37748736])
    eq("Exact63 bounded exporter members",len(exporter.ALLOWLIST),63)
    check("Exporter excludes old supplier source/object bodies",not any(any(oldname.replace(".","/") in path for oldname in oa.OLD)for path,_ in exporter.ALLOWLIST))
    for name in driver.MODULES:
        for suffix in(".olean",".trace"):
            check("Exporter includes new outcome or absence "+name+suffix,root_run+"run/work/"+name.replace(".","/")+suffix in {n for n,_ in exporter.ALLOWLIST})
    expected_context=json.loads(files["EXPECTED_ACCEPTANCE_CONTEXT.json"])
    eq("Expected acceptance control exact",expected_context["prepared_control"],p["prepared_control"])
    eq("Expected acceptance current modules",expected_context["modules"],spec["modules"])
    eq("Expected acceptance original failure is not credit",expected_context["original_failed_context"],{"candidate":"3511b6e1ec08306836960ef01bde0dc96c5aabc0","custody_commit":p["required_primary_parent"],"run_id":51982290859,"attempt":1,"job_id":160721305892,"native_processes":1,"accepted_modules":0})
    author_raw=read(root/"reports/AUTHOR_DATA_REVIEW.json","author_data_review");author=json.loads(author_raw)
    eq("Author proposal pin matches actual frozen body",author["proposal"],pin(proposal_raw))
    eq("Author3157 recorded passing checks", [author["checks"],len(author["results"])],[3157,3157])
    check("Author all recorded data checks pass",all(x["passed"]for x in author["results"]))
    eq("Author12 rejection records",len(author["negative_cases"]),12)
    check("Author data-only qualifications explicit",author["execution"]=={"native":0,"old_binary_or_trace_reads":0,"provider_original_requests":0,"ref_actions":0})
    check("Actual copied-object positive claim is qualified","not a positive binary copy" in author["qualification"])
    findings=[
      "The new packet remains inactive and uses a fresh owned R1 branch. Required primary is the genuine4ed original-failure commit; candidate/ref/activation/intake stay Root-only.",
      "All491 complete payload entries and158 binary Git trees reconstruct exactly. Every335 referenced body is unchanged from the exact previously reviewed434-body payload; current156 inline bodies were fully hashed.",
      "All434 baseline bodies are preserved at their current path or explicit history. Exactly12 baseline paths differ,57 paths are added and no path is deleted.",
      "The narrow executable change is three driver data literals, two preparer location literals and four review-count/receipt literals in the source adapter. All other code and every driver/preparer function body are unchanged.",
      "The original225+22 full source report retains its original-byte authority. Genuine184+12 current delta review separately binds final359, repaired source12276/b26ed88f and unchanged full2 audit; it also binds the original full review.",
      "The current source adapter requires four distinct review records for four endpoints. Removing either original or delta evidence, lying about review status/identity, or eliminating current-source binding is rejected.",
      "The only new Lean source changes are the already independently reviewed Nat.strongRecOn and ind-case replacements. This controller review does not repeat that mathematical review.",
      "The later two sources, metadata rows and all full4 literal audits remain byte-identical. Full endpoint distribution is2/1/1 in the original topological target order.",
      "Actual literal import closure is exactly three new plus five accepted old modules. QNine, MirroredNext and EightOne remain validation-only original-context modules and are not staged as semantic suppliers.",
      "The accepted suffix Root admission and its complete original three/full6/old4 prefix context, plus separate genuine E17 admission/later custody, are validated by unchanged production data guards.",
      "All five actual old source texts match accepted descriptors. Six old object/trace bodies are deliberately not read; only their genuine pinned descriptors are used in the preparation model.",
      "No positive actual-copy fixture is claimed. The expected copy receipt is independently constructed from exact descriptors and validated context, and equals the original actual copy receipt byte-for-byte. Missing or fake actual material is rejected.",
      "A separate Python decoder checked the already-saved original Git log:32 exact texts,31 explicit absences and all63 ordered allowlist entries. No provider-original endpoint was acquired.",
      "The38-file original failure directory, complete original log, Root report and all32 original decoded bodies are preserved exactly. The aggregate remains FAILED with one native stage and no accepted prefix or object.",
      "The failed original compile's generated sorryAx and unavailable-induction diagnostic carry no acceptance credit. The source-local autoImplicit option remains distinguished from actual argv.",
      "The independent model reproduces the actual original55288/96acf7 control and current55475/63ac6f22 control byte-for-byte, including Python Path component ordering and all95 staged file descriptors.",
      "Current prepared membership grows by exactly the new delta-review file. control.json remains outside its own map; no unverified binary is materialized.",
      "All original native686 bytes, run_stage2118 bytes, checker/runtime identity,8GiB/1200/thread1 limits, strict warnings and SAME-object replay/full-audit order are unchanged.",
      "Partial failures remain preserved by unchanged outcome, console export and artifact-upload paths. Export bounds remain24MiB raw/36MiB console and explicit absence statuses are retained.",
      "The rendered workflow changes only the reviewed R1 identity/path literals and exact manifest/control hashes, preserving read-only permissions, explicit bash, pinned actions and existing runtime destination.",
      "Actual Python AST and pure data validators ran; no driver/preparer main, Lean compilation, checker replay, runtime hydration, provider-original endpoint or ref action ran.",
      "Meaningful negative data cases exercise missing evidence, stale bytes, false verdicts, wrong reviewer/current pin, missing old context, fake material and unsafe paths, without changing production files.",
      "Root must independently bind the actual candidate tree, critical files, branch state and absent candidate run before activation. This verdict makes no new proof-acceptance claim."
    ]
    history_raw=read(Path(__file__).parent/"REVIEWER_HARNESS_HISTORY.json","independent_reviewer_harness_history");history=json.loads(history_raw)
    eq("Preserved failed reviewer program exact",pin(history["failed_program"]["content"].encode()),history["failed_program"]["pin"])
    eq("Reviewer-only custody-count schema correction",history["events"][0]["observed_failure"],{"exit_code":1,"line":393,"assertion":"Original accepted modules empty","expected":[],"actual":0})
    eq("No payload or source correction from reviewer history",[history["payload_changes"],history["source_changes"],history["native"],history["provider_original_acquisitions"]],[0,0,0,0])
    findings.append("One reviewer-only schema assertion expected an empty list where the custody manifest declares accepted_modules as integer0. The failed checker and exact correction are retained; the original result empty-list field is checked separately. No payload/source bytes changed.")
    report={
      "schema":"p196-independent-generic3-r1-controller-review-v1",
      "status":"PASS_INDEPENDENT_CONTROLLER_REVIEW_PENDING_ROOT_BINDING",
      "reviewer":"verification_route","controller_author":"support_witness_lean",
      "program":pin(Path(__file__).read_bytes()),"proposal":pin(proposal_raw),"baseline":pin(base_raw),
      "prior_independent_controller_review":pin(prior_raw),"check_count":len(CHECKS),"checks":CHECKS,
      "negative_case_count":len(NEGATIVES),"negative_cases":NEGATIVES,"finding_count":len(findings),"findings":findings,
      "scope":scope,"payload":{"tree":tree,"files":len(entries),"trees":len(trees),"inline":len(files),"references":len(entries)-len(files),"baseline_retained":len(old_entries),"modified":len(changed),"added":57},
      "source_authorities":authority,"module_order":driver.MODULES,"semantic_old_order":oa.OLD,
      "validation_only_modules":oldspecification["validation_only_modules"],"full_endpoint_table":[{"module":r["module"],"endpoints":r["endpoints"],"type_examples":r["type_examples"]}for r in spec["modules"]],
      "prepared_control":pin(current_control),"prepared_file_count":len(prepared),"prepared_file_pins":prepared,
      "original_actual_control":pin(original_control_raw),"actual_source_validation":source_receipt,
      "accepted_context_pin":pin(dump(context)),"expected_copy_receipt":expected_copy,
      "original_failure":{"custody_commit":p["required_primary_parent"],"candidate":failure["candidate"],"run":51982290859,"job":160721305892,"attempt":1,"log":pin(log_raw),"independently_decoded_files":len(original["files"]),"absences":len(original["absent"]),"frames":original["frames"],"accepted_modules":0,"original_native":1},
      "ast_function_bindings":function_records,"native_block":pin(native),"run_stage":pin(stage),
      "manifest":p["manifest"],"workflow":shape(p["workflow"]),"input_pins":INPUT_PINS,
      "execution":{"actual_python_ast_and_data":True,"native":0,"old_binary_or_trace_body_reads":0,"provider_original_acquisitions":0,"ref_actions":0,"production_files_modified":False,"positive_actual_binary_copy_claimed":False},
      "reviewer_harness_history":pin(history_raw),"root_activation_required":True,"payload_corrections_required":False}
    output.mkdir(parents=True,exist_ok=True)
    report_raw=dump(report);(output/"INDEPENDENT_CONTROLLER_REVIEW.json").write_bytes(report_raw)
    reproduction={"schema":"p196-independent-generic3-r1-controller-reproduction-v1","program":report["program"],"report":pin(report_raw),
      "entrypoint":"python3 independent_controller_review.py --root AUTHOR_WORKSPACE --prior-review ORIGINAL_REVIEW --output NEW_DIRECTORY",
      "inputs":INPUT_PINS,"expected":{"checks":len(CHECKS),"negative_cases":len(NEGATIVES),"findings":len(findings)},
      "native":0,"old_binary_reads":0,"provider_original_acquisitions":0,"metadata_outside_payload":True}
    (output/"REPRODUCTION.json").write_bytes(dump(reproduction))
    print(json.dumps({"status":report["status"],"checks":len(CHECKS),"negative_cases":len(NEGATIVES),"findings":len(findings),"report":pin(report_raw),"program":report["program"],"reproduction":pin(dump(reproduction))}))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,required=True);parser.add_argument("--prior-review",type=Path,required=True);parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args();main(args.root,args.prior_review,args.output)
