"""Source-only transport adaptation. This script never imports the proof runner."""
from pathlib import Path
import ast
import hashlib
import json

BASE = Path('/tmp/p196-ffba-native737-2rpccpm5')
PACKET = BASE / 'packet'
OUT = BASE / 'local_adapter'
original = (PACKET / 'run_new.py').read_text()
source = original
spans = []

def replace_once(label, before, after):
    global source
    assert source.count(before) == 1, (label, source.count(before))
    offset = source.index(before)
    spans.append({'label': label, 'stage_offset': offset, 'before': before, 'after': after})
    source = source[:offset] + after + source[offset + len(before):]

def replace_between(label, start, end, after):
    begin = source.index(start)
    finish = source.index(end, begin)
    replace_once(label, source[begin:finish], after)

replace_once('explicit local context imports', 'import argparse\n', 'import argparse\nimport datetime\nimport platform\n')
replace_once('honest local module description',
    '"""Compile only ordered new targets using two exact accepted-byte donors."""',
    '"""LOCAL737: exact ordered new-only gate using supplied donor bytes and a restored runtime.\nNo GitHub run is claimed. No download, runtime install, accepted rebuild or retry.\nRoot review is required before the sole explicit invocation.\n"""')

local_helpers = r'''
LOCAL_CANDIDATE = "586bc02995bc3b6dcf4741fe904e88e3a3b8fa2b"
LOCAL_PACKET = Path("/tmp/p196-ffba-native737-2rpccpm5/packet")
LOCAL_MANIFEST_SHA = "59072d9808018c552198664772acde5eec2873765369cb87d37aaa4c7dd39006"
LOCAL_PLAN_SHA = "1bc054624f29a14010ddb67c653b747f1bb9d815b4a7a61ff5784151b58dce11"
LOCAL_BUILDER_SHA = "28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00"
LOCAL_RUNTIME_ROOT = Path("/workspace/shared/p196-d13-recovery644/runtime")
LOCAL_RUNTIME_MANIFEST = Path("/workspace/shared/p196-d13-recovery644/files_manifest.json")
LOCAL_RESTORE_RECEIPT = Path("/workspace/shared/p196-d13-recovery644/RUNTIME_RESTORE_RECEIPT.json")
LOCAL_RESTORE_SHA = "55ed19dd496aa538e4f1db9093159ab7275c8946f7d0f61224f972980cb55c5c"
LOCAL_ONCE_INTENT = Path("/tmp/p196-ffba-native737-2rpccpm5/LOCAL737_EXECUTION_INTENT.json")

def regular_absolute(path):
    require(path.is_absolute() and path == path.resolve(strict=True) and
            path.is_file() and not path.is_symlink(), "Canonical existing regular file required")
    return path

def write_once_fsynced(path, value):
    require(path.parent.is_dir() and not path.parent.is_symlink(), "Intent parent differs")
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    payload = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with os.fdopen(os.open(path, flags, 0o600), "wb") as stream:
        stream.write(payload)
        stream.flush()
        os.fsync(stream.fileno())
    descriptor = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)

def required_accepted_closure(core, targets):
    table = {r["module"]: r for r in core["pairs"]}
    new = {t["module"] for t in targets}
    todo = [d for t in targets for d in t["direct_imports"]
            if d.startswith("P196.") and d not in new]
    needed = set()
    while todo:
        module = todo.pop()
        if module in needed:
            continue
        require(module in table, "Accepted closure member absent")
        needed.add(module)
        todo.extend(d for d in table[module]["imports"] if d.startswith("P196."))
    return [r for r in core["pairs"] if r["module"] in needed]

def bind_local_runtime(packet, frozen_plan, work):
    require(digest(LOCAL_RESTORE_RECEIPT) == LOCAL_RESTORE_SHA,
            "Original local runtime restoration receipt differs")
    receipt = read(LOCAL_RESTORE_RECEIPT)
    require(receipt["schema"] == "p196.d13.original-runtime-freshhost644.v1" and
            receipt["status"] == "ALL5116_ORIGINAL_ENTRIES_VERIFIED" and
            receipt["root"] == str(LOCAL_RUNTIME_ROOT) and
            receipt["original_zip_sha256"] == frozen_plan["runtime"]["sha256"] and
            receipt["manifest_sha256"] == frozen_plan["runtime"]["manifest_sha256"] and
            receipt["files"] == 4648 and receipt["directories"] == 456 and
            receipt["symlinks"] == 12 and receipt["file_bytes"] == frozen_plan["runtime"]["file_bytes"] and
            receipt["proof_compiles"] == receipt["proof_replays"] == 0 and
            receipt["old_invocation_repeated"] is False, "Runtime restoration authority differs")
    verifier = load_module(packet / "install_runtime36.py", "local737_runtime_readonly_verifier")
    manifest_bytes = LOCAL_RUNTIME_MANIFEST.read_bytes()
    _, rows, directories = verifier.validate_manifest(manifest_bytes)
    inventory = verifier.inspect_tree(LOCAL_RUNTIME_ROOT, rows, directories)
    require(len(rows) == 5116 and len(inventory) == 5118, "Restored runtime inventory differs")
    write(work / "evidence" / "runtime_before.json", inventory)
    plan = json.loads(json.dumps(frozen_plan))
    plan["runtime"].update(root=str(LOCAL_RUNTIME_ROOT),
                           lean=str(LOCAL_RUNTIME_ROOT / "lean4/bin/lean"),
                           checker=str(LOCAL_RUNTIME_ROOT / "checker/.lake/build/bin/lean4checker"),
                           manifest=str(LOCAL_RUNTIME_MANIFEST), receipt=str(LOCAL_RESTORE_RECEIPT))
    inspect_tools(plan)
    mapping = {k: {"frozen_hosted": frozen_plan["runtime"][k], "actual_local": plan["runtime"][k]}
               for k in ("root", "lean", "checker", "manifest", "receipt")}
    write(work / "evidence" / "runtime_path_binding.json", {
        "schema": "p196-local737-runtime-binding/v1", "paths": mapping,
        "original_runtime_restoration_receipt": receipt,
        "original_runtime_restoration_receipt_sha256": LOCAL_RESTORE_SHA,
        "runtime_tools_executed_by_binding": 0, "runtime_installs": 0,
        "manifest_entries": len(rows), "installed_entries": len(inventory)})
    return plan, verifier, rows, directories, inventory

def require_fixed_resources(plan):
    expected = {"rlimit_as_bytes": 8589934592, "rlimit_cpu_seconds": 1200,
                "subprocess_wall_timeout_seconds": 1200, "max_heartbeats": 4000000,
                "lean_flag": "-j1", "lean_threads": 1, "cpu_affinity_slots": 1,
                "pre_build_memory_available_bytes": 8858370048}
    require(all(plan["resources"][k] == value for k, value in expected.items()),
            "Frozen proof resources differ")
    require(plan["resources"]["guards_changed"] is False, "Frozen resource declaration differs")

'''
replace_once('local immutable bindings and read-only runtime adapter',
             'def run(packet, work, manifest_sha):\n',
             local_helpers + 'def run(packet, work, manifest_sha, donor_zip, local_execution_id):\n')

replace_once('fresh local execution ledger',
'''    work.mkdir(mode=0o700)
    report = {"schema": "p196-native737-original/v1", "status": "INITIALIZING", "builder_calls": 0,''',
'''    work.mkdir(mode=0o700)
    write_once_fsynced(LOCAL_ONCE_INTENT, {
        "schema": "p196-local737-once-intent/v1", "execution_id": local_execution_id,
        "context": "EXPLICIT_LOCAL_EXECUTION_NOT_A_GITHUB_RUN", "candidate": LOCAL_CANDIDATE,
        "packet": str(packet), "manifest_sha256": manifest_sha, "plan_sha256": LOCAL_PLAN_SHA,
        "controller_sha256": digest(Path(__file__)), "trusted_builder_sha256": LOCAL_BUILDER_SHA,
        "work": str(work), "supplied_donor_archive": str(donor_zip),
        "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "process_id": os.getpid(), "no_automatic_retry": True, "root_intake_pending": True})
    report = {"schema": "p196-local737-original/v1", "status": "INITIALIZING", "builder_calls": 0,''')
replace_once('honest local report context',
'''              "new_job": {k: os.environ.get(k) for k in
              ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")}}
    result_path = work / "evidence" / "original_result.json"''',
'''              "local_execution": {"execution_id": local_execution_id, "context": "LOCAL",
                  "candidate_provenance": LOCAL_CANDIDATE, "github_run_created": False,
                  "host": platform.node(), "process_id": os.getpid(),
                  "once_intent": str(LOCAL_ONCE_INTENT), "once_intent_sha256": digest(LOCAL_ONCE_INTENT)},
              "runtime_install_calls": 0, "donor_archive_opens": 0}
    result_path = work / "evidence" / "local_result.json"''')
replace_once('local runtime bookkeeping',
             '    runtime_ready = False\n',
             '    runtime_ready = False\n    runtime_verifier, runtime_rows, runtime_directories, runtime_before = None, None, None, None\n    frozen_plan, donor_before = None, None\n')
replace_once('frozen packet identity before controls',
             '        require(digest(packet / "MANIFEST.json") == manifest_sha, "Manifest differs")\n',
'''        require(packet == LOCAL_PACKET and manifest_sha == LOCAL_MANIFEST_SHA and
                digest(packet / "MANIFEST.json") == manifest_sha and
                digest(packet / "PLAN.json") == LOCAL_PLAN_SHA and
                digest(packet / "trusted_build.py") == LOCAL_BUILDER_SHA, "Frozen local packet differs")
''')
replace_once('local context replaces unavailable hosted run context',
'''        require(report["new_job"]["GITHUB_RUN_ATTEMPT"] == "1" and
                report["new_job"]["GITHUB_REF_NAME"] == plan["branch"] and
                all(report["new_job"].values()), "Wrong original run scope")''',
'''        frozen_plan = json.loads(json.dumps(plan))
        require_fixed_resources(frozen_plan)
        require(re.fullmatch(r"[A-Za-z0-9_.-]{1,96}", local_execution_id) is not None,
                "Explicit local execution identity required")
        require(plan["target_count"] == 136 and plan["theorem_bodies"] == 1873 and
                plan["public_audits"] == 1873 and plan["selected_pair_count"] == 639,
                "Frozen local scope differs")''')

replace_between('local copy resources and exact closure distinction',
'''        require(plan["runtime"]["provider_id"] in donors, "Runtime donor is absent")
''',
'''        report.update(plan_sha256=digest(packet / "PLAN.json"), manifest_sha256=manifest_sha,
''',
'''        require(plan["runtime"]["provider_id"] in donors and
                plan["donor_order"] == ["original736"], "Exact local donor scope differs")
        closure = required_accepted_closure(core, targets)
        require(len(closure) == 341 and {r["module"] for r in closure} <= seen,
                "Required accepted closure differs")
        write(work / "evidence" / "required_accepted_closure.json", closure)
        report["accepted_data_scope"] = {
            "catalog_pairs": plan["accepted_count"], "selected_donor_pairs": len(pairs),
            "required_transitive_pairs": len(closure), "copied_and_guarded_pairs": len(pairs),
            "reason": "Keep all639 exact original selected pairs and the unchanged accepted-input guard loop; only341 are required by the136 new targets.",
            "accepted_compile_calls": 0, "accepted_replay_calls": 0}
        require(memory_available() >= plan["resources"]["pre_install_memory_available_bytes"] and
                shutil.disk_usage(work).free >=
                    sum(r["source_bytes"] + r["object_bytes"] for r in pairs) +
                    plan["runtime"]["bytes"] + plan["source_bytes"] +
                    plan["resources"]["pre_install_disk_free_bytes"],
                "Insufficient memory or local-copy disk reserve")
        report["transport_preconditions"] = {
            "fresh_runtime_install": False, "tmpfs_install_reserve_applicable": False,
            "reason": "Use the existing exact restored runtime without writing to it; no runtime installation or network download occurs.",
            "proof_resource_caps_changed": False}
''')

replace_between('supplied immutable donor instead of downloader',
'''        downloader = load_module(packet / "historical_inventory_downloader.py", "native737_downloader")
''',
'''        write(work / "evidence" / "copied_members.json", members)
''',
'''        donor_zip = regular_absolute(donor_zip)
        donor = donors["original736"]
        donor_before = identity(donor_zip)
        require(donor_before == {"bytes": donor["size_in_bytes"], "sha256": donor["sha256"]},
                "Supplied original736 ZIP differs")
        archive_paths["original736"] = donor_zip
        report["supplied_donor_archive"] = {"path": str(donor_zip), **donor_before,
            "original_artifact_id": donor["id"], "original_run": donor["run"],
            "original_head": donor["head"], "retrieved_by_this_controller": False}
        members = []
        for provider_id in plan["donor_order"]:
            donor_members = []
            selected = [r for r in pairs if r["provider_id"] == provider_id]
            report["donor_archive_opens"] += 1
            write(result_path, report)
            with zipfile.ZipFile(archive_paths[provider_id]) as archive:
                require(len(archive.infolist()) <= 10000 and
                        sum(i.file_size for i in archive.infolist()) <= 2 * 1024**3,
                        "Unexpected donor expansion")
                for row in selected:
                    for kind, extension in (("source", ".lean"), ("object", ".olean")):
                        destination = root / (row["module"].replace(".", "/") + extension)
                        item = copy_member(archive, row[kind + "_member_suffix"], destination,
                                           row[kind + "_bytes"], row[kind + "_sha256"])
                        item.update(module=row["module"], kind=kind, provider_id=provider_id)
                        donor_members.append(item)
                rt = plan["runtime"]
                item = copy_member(archive, rt["archive_suffix"], runtime_zip, rt["bytes"], rt["sha256"])
                item.update(kind="runtime_provenance_only_not_installed", provider_id=provider_id)
                donor_members.append(item)
            require(len(donor_members) == 2 * donor["expected_pairs"] + 1 and
                    len({r["archive_prefix"] for r in donor_members}) == 1,
                    "Local donor selection/prefix differs")
            members.extend(donor_members)
            write(work / "evidence" / (provider_id + "_copied_members.json"), donor_members)
        require(report["download_calls"] == 0 and report["donor_archive_opens"] == 1 and
                len(members) == 2 * len(pairs) + 1 and runtime_zip.is_file(),
                "Complete local donor copy differs")
''')

replace_between('existing runtime exact validation instead of installation',
'''        require(all(not Path(plan["runtime"][k]).exists() for k in ("root", "manifest", "receipt")),
''',
'''        for target in targets:
            staged = root / (target["module"].replace(".", "/") + ".lean")
''',
'''        env = dict(os.environ)
        env.pop("P196_GITHUB_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        plan, runtime_verifier, runtime_rows, runtime_directories, runtime_before = \\
            bind_local_runtime(packet, frozen_plan, work)
        runtime_ready = True
        report["runtime_receipt_sha256"] = digest(Path(plan["runtime"]["receipt"]))
        report["runtime_path_binding_sha256"] = digest(work / "evidence" / "runtime_path_binding.json")
        write(work / "evidence" / "local_execution_plan.json", plan)
        report["local_execution_plan_sha256"] = digest(work / "evidence" / "local_execution_plan.json")
        write(result_path, report)
''')

replace_once('durable per-target intent before unchanged build call',
'''            write(result_path, report)
            builder.build(target["module"])
''',
'''            write(result_path, report)
            intent_dir = work / "evidence" / "target_intents"
            intent_dir.mkdir(exist_ok=True)
            write_once_fsynced(intent_dir / (str(target["position"]).zfill(3) + ".json"), {
                "schema": "p196-local737-target-intent/v1", "execution_id": local_execution_id,
                "target": target, "builder_call_ordinal": report["builder_calls"],
                "trusted_builder_sha256": digest(packet / "trusted_build.py"),
                "local_execution_plan_sha256": report["local_execution_plan_sha256"],
                "fresh_object_absent": not staged.with_suffix(".olean").exists(),
                "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                "automatic_retry": False})
            builder.build(target["module"])
''')
replace_once('honest local accepted-count label',
             'accepted_count_after_remote_run=plan["accepted_count"]',
             'accepted_count_after_local_run=plan["accepted_count"]')
replace_once('full restored runtime and donor post-binding',
'''                report["runtime_tools_and_zip_unchanged"] = True
''',
'''                report["runtime_tools_and_zip_unchanged"] = True
                runtime_after = runtime_verifier.inspect_tree(
                    LOCAL_RUNTIME_ROOT, runtime_rows, runtime_directories)
                write(work / "evidence" / "runtime_after.json", runtime_after)
                require(runtime_after == runtime_before, "Restored runtime tree changed")
                report["restored_runtime_tree_unchanged"] = True
            if donor_before is not None:
                require(identity(donor_zip) == donor_before, "Supplied original donor changed")
                report["supplied_original_donor_unchanged"] = True
            require(digest(LOCAL_ONCE_INTENT) == report["local_execution"]["once_intent_sha256"],
                    "Once-only local intent changed")
''')
replace_once('honest local diagnostic schema',
             '"p196-native737-failed-log-prefix/v1"', '"p196-local737-failed-log-prefix/v1"')
replace_between('explicit local entry point; no implicit proof run',
'''def main():
''',
'''if __name__ == "__main__":
''',
'''def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--donor-zip", type=Path, required=True)
    parser.add_argument("--execution-id", required=True)
    parser.add_argument("--execute-reviewed-local737", action="store_true")
    args = parser.parse_args()
    require(args.execute_reviewed_local737, "Root must explicitly authorize the reviewed local invocation")
    packet = LOCAL_PACKET
    require(packet.is_dir() and packet.resolve(strict=True) == packet and
            args.work.is_absolute() and ".." not in args.work.parts and
            not os.path.lexists(args.work) and args.work.parent.is_dir() and
            args.work.parent.resolve(strict=True) == args.work.parent and
            packet not in args.work.parents and
            LOCAL_RUNTIME_ROOT not in args.work.parents, "Canonical separate fresh work directory required")
    regular_absolute(args.donor_zip)
    require(digest(packet / "MANIFEST.json") == LOCAL_MANIFEST_SHA and
            digest(packet / "PLAN.json") == LOCAL_PLAN_SHA and
            digest(packet / "trusted_build.py") == LOCAL_BUILDER_SHA,
            "Frozen control identity differs before local intent")
    require(not os.path.lexists(LOCAL_ONCE_INTENT), "Prior local execution intent exists; never retry automatically")
    return run(packet, args.work, LOCAL_MANIFEST_SHA, args.donor_zip, args.execution_id)

''')

replace_once('bind the added controller in its local report',
'''                  "host": platform.node(), "process_id": os.getpid(),
''',
'''                  "host": platform.node(), "process_id": os.getpid(),
                  "controller_sha256": digest(Path(__file__)),
''')
replace_once('added local controller integrity helper',
'''def require_fixed_resources(plan):
''',
'''def inspect_local_controller(report):
    require(digest(LOCAL_ONCE_INTENT) == report["local_execution"]["once_intent_sha256"] and
            digest(Path(__file__)) == report["local_execution"]["controller_sha256"] and
            read(LOCAL_ONCE_INTENT)["controller_sha256"] == report["local_execution"]["controller_sha256"],
            "Local controller or exclusive intent changed")

def require_fixed_resources(plan):
''')
replace_once('initial local controller check',
'''        inspect_controls(packet, manifest)
        manifest_paths =''',
'''        inspect_controls(packet, manifest)
        inspect_local_controller(report)
        manifest_paths =''')
replace_once('pre-target local controller check',
'''            inspect_controls(packet, manifest)
            inspect_tools(plan)
            require(memory_available()''',
'''            inspect_controls(packet, manifest)
            inspect_local_controller(report)
            inspect_tools(plan)
            require(memory_available()''')
replace_once('post-target local controller check',
'''            inspect_controls(packet, manifest)
            inspect_tools(plan)
            prefix_rows.append''',
'''            inspect_controls(packet, manifest)
            inspect_local_controller(report)
            inspect_tools(plan)
            prefix_rows.append''')
replace_once('final local controller check',
'''                inspect_controls(packet, manifest)
                require(digest(packet / "MANIFEST.json")''',
'''                inspect_controls(packet, manifest)
                inspect_local_controller(report)
                require(digest(packet / "MANIFEST.json")''')

ast.parse(source, filename='run_local.py')
reconstructed = source
for row in reversed(spans):
    at = row['stage_offset']
    assert reconstructed[at:at+len(row['after'])] == row['after'], row['label']
    reconstructed = reconstructed[:at] + row['before'] + reconstructed[at+len(row['after']):]
assert reconstructed == original

def identity(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}

def function_map(text):
    lines = text.splitlines(keepends=True)
    return {n.name: ''.join(lines[n.lineno-1:n.end_lineno])
            for n in ast.parse(text).body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

old_functions, new_functions = function_map(original), function_map(source)
preserved = [n for n in old_functions if n not in ('run','main')]
assert all(old_functions[n] == new_functions[n] for n in preserved)
assert (PACKET / 'trusted_build.py').read_bytes().__len__() == 4435
assert hashlib.sha256((PACKET / 'trusted_build.py').read_bytes()).hexdigest() == '28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
OUT.mkdir(exist_ok=True)
existing = OUT / 'run_local.py'
if existing.exists() and existing.read_text() != source:
    old_bytes = existing.read_bytes()
    historical = OUT / ('historical-' + hashlib.sha256(old_bytes).hexdigest() + '.py')
    if historical.exists(): assert historical.read_bytes() == old_bytes
    else: historical.write_bytes(old_bytes)
(OUT / 'run_local.py').write_text(source)
delta = {'schema': 'p196-local737-exact-source-transport-delta/v1',
         'status': 'SOURCE_ONLY_NOT_INVOKED', 'before': identity(original), 'after': identity(source),
         'original_path': str(PACKET / 'run_new.py'), 'local_path': str(OUT / 'run_local.py'),
         'complete_before': original, 'complete_after': source, 'ordered_spans': spans,
         'inverse_exact': True,
         'unchanged_helper_functions': [{'name': n, 'identity': identity(old_functions[n]),
                                         'full_definition': old_functions[n]} for n in preserved],
         'trusted_builder': {'identity': identity((PACKET / 'trusted_build.py').read_bytes()),
                             'full_text': (PACKET / 'trusted_build.py').read_text(), 'changed': False},
         'execution': {'adapter_invocations': 0, 'Lean_calls': 0, 'checker_calls': 0,
                       'network_calls': 0, 'ref_mutations': 0, 'source_only_ast_parse': 1}}
(OUT / 'EXACT_TRANSPORT_DELTA.json').write_text(json.dumps(delta, indent=2, sort_keys=True)+'\n')
print(json.dumps({'adapter': str(OUT / 'run_local.py'), 'identity': identity(source),
                  'delta': str(OUT / 'EXACT_TRANSPORT_DELTA.json'),
                  'spans': len(spans), 'unchanged_helpers': preserved,
                  'adapter_invocations': 0}, indent=2))
