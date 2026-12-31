#!/usr/bin/env python3
"""Thirty owned runtime cases. Two use tiny local Git fixtures; no external network, Lean execution or authority."""
import copy
import gzip
import io
import json
from pathlib import Path
import tempfile
import types
import unittest
from unittest import mock
import integration_controller as C

def pin_fixture():
    return C.pin(b"owned synthetic fixture only\n")

def transport_fixture():
    return copy.deepcopy(C.SPEC["input_transport_contract"]["selected_custody"])

def legacy_transport_fixture():
    contract = C.SPEC["legacy_input_transport_contract"]
    return {"kind": "saved-artifact-recovery-custody", "commit": "4"*40, "tree": "5"*40,
            "ref": "refs/heads/organization/physical-ledger-recovery-" + "b"*40,
            "catalog_path": "catalog.json", "catalog": pin_fixture(),
            "selected_prefix": "outputs", "source_controller": contract["source_controller"],
            "source_root_adoption": contract["source_root_adoption"],
            "publication_parent": {"ref": "refs/heads/organization/physical-reorganization-validation",
                                   "commit": "6"*40, "tree": "7"*40}}

def legacy_transport_scope_fixture():
    """Select the whole authenticated earlier scope for its retained offline fixtures only."""
    import ast
    raw=(C.BUNDLE/"metadata-input"/"current95-SOURCE.json").read_bytes()
    C.need(C.pin(raw)==C.SPEC["typed_metadata_input"]["producer_SOURCE"],
           "OWNED_LITERAL_CURRENT95_SOURCE")
    source=C.parsed(raw)
    rows=[r for r in source["records"] if r["role"]=="current/controller.py"]
    C.need(len(rows)==1,"OWNED_ONE_PRIOR_CONTROLLER")
    body=rows[0]["raw"]
    C.need(C.pin(body.encode("utf-8"))==rows[0]["identity"]
           ==source["current_operative"]["integration_controller.py"],
           "OWNED_WHOLE_PRIOR_CONTROLLER")
    nodes=[n for n in ast.parse(body).body if isinstance(n,ast.FunctionDef) and n.name=="transport_scope"]
    C.need(len(nodes)==1,"OWNED_ONE_LITERAL_TRANSPORT_SCOPE")
    namespace={"SPEC":C.SPEC,"LIMITS":C.LIMITS,"need":C.need,"complete_pin":C.complete_pin,"re":C.re}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),"<owned-literal-prior-transport-scope>","exec"),namespace)
    return namespace["transport_scope"]

def recovery_DATA_fixture(transport, files):
    contract = C.SPEC["legacy_input_transport_contract"]
    return {"recovery": {"source": contract["source_controller"],
                "Root_source_review": contract["source_root_adoption"],
                "actual_current_cases": {"relay": 26, "saved_custody": 14, "upload_guard": 6},
                "current_terminal": pin_fixture(), "current_publication": pin_fixture()},
            "custody": {"kind": "saved-artifact-recovery-custody", "commit": transport["commit"],
                "tree": transport["tree"], "catalog": transport["catalog"],
                "parent": transport["publication_parent"]["commit"], "complete_files": 97,
                "all_eight_raw_outputs_bound": True},
            "original_member_inventory": contract["observed_records"]["original_member_inventory"],
            "original_validation": contract["observed_records"]["original_validation"],
            "whole_saved_gzip_inverse": True, "original_wrapper_outcome": "FAILED",
            "original_snapshot_members": 412, "candidate": None, "canonical_gate_acceptance": None,
            "authority": None, "original_source_process": {"phase": "22-post14d-integration",
                "exit_code": 0, "status": "PASS", "complete_streams": True, "complete_cleanup": True}}

def publication_fixture(transport):
    phase = {"exit_code": 0, "status": "PASS", "failure": None, "spawn_outcome": "PROCESS_RETURNED",
             "stream_complete": True, "overflow": False,
             "cleanup": {"complete": True, "survivors": [], "errors": []}}
    publication = {"schema": "p196.saved-recovery.native-custody.v1.publication",
        "status": "PUBLISHED_RECOVERY_CUSTODY",
        **{k: transport[k] for k in ("commit", "tree", "ref", "catalog")},
        "parent": transport["publication_parent"]["commit"],
        "advertised_local_exclusion": transport["publication_parent"],
        "push_attempts": 1, "creation_only_expected_old": None, "main_updates": 0,
        "validation_ref_updates": 0, "original_producer_requests": 0,
        "candidate": None, "native_acceptance": None, "push_phase": phase}
    terminal = {"schema": "p196.saved-recovery.native-custody.v1.terminal",
        "status": "COMPLETE_RECOVERY_CUSTODY", "failure": None, "publication": publication,
        "producer_rerun": False, "original_producer_requests": 0, "original_LOG_requests": 0,
        "candidate": None, "canonical_gate_acceptance": None, "native_acceptance": None}
    return terminal, publication

def authority_fixture():
    return {"enabled": True, "scope": "reviewed-current95-typed-input-append-and-fresh-custody",
            "nonce": "a"*40, "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T02:00:00Z",
            "activation_limit": 1, "event_name": "push", "controller_ref": "refs/heads/main",
            "main_before": {"commit": "1"*40, "tree": "2"*40},
            "owner_agent_id": 999999, "ownership_at_issue": {"agent_id": 999999,
                "fences": {"assembly": 1, "transport": 1, "organization": 1}, "receipt": pin_fixture()},
            "target": {"commit": C.HEAD, "tree": C.TREE},
            "input_metadata_DATA": C.SPEC["typed_metadata_input"]["Root_DATA_adoption"],
            "input_metadata_producer_SOURCE": C.SPEC["typed_metadata_input"]["producer_SOURCE"], "original_artifact_requests": 0,
            "original_log_requests": 0, "native_commands": 0,
            "custody_ref": C.SPEC["publication_scope"]["prefix"] + "a"*40, "custody_expected_old": None,
            "custody_push_limit": 1, "main_updates": 0, "validation_ref_updates": 0,
            "existing_ref_rewrites": 0, "publication_base": {
                "ref": "refs/heads/organization/physical-reorganization-validation",
                "commit": C.HEAD, "tree": C.TREE}}

def event_fixture():
    c = {"schema": C.SCHEMA + ".Root-controls", "status": "GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW",
         "repository": C.SPEC["repository"], "specification": C.SPEC_PIN,
         "target": {"commit": C.HEAD, "tree": C.TREE}, "mode": "typed-current95-input-accepted-append-and-two-gates",
         "full_generation": False, "later_intake_included": True, "native_commands": 0,
         "authority": authority_fixture(), "append_source_adoption": C.SPEC["append_source_adoption"],
         "profile": C.SPEC["profile"], "table": C.SPEC["table"],
         "current_successful_input": pin_fixture(), "input_transport": transport_fixture(),
         "input_metadata_DATA": C.SPEC["typed_metadata_input"]["Root_DATA_adoption"],
         "input_metadata_producer_SOURCE": C.SPEC["typed_metadata_input"]["producer_SOURCE"],
         "metadata_owner_binding": None, "metadata_owner_report": None,
         "metadata_owner_admission": None}
    for key in ("controller_source", "root_source_review", "independent_source_review",
                "root_input_review", "input_DATA_adoption", "input_binding"):
        c[key] = pin_fixture()
    c["input_DATA_adoption"]=C.SPEC["typed_metadata_input"]["Root_DATA_adoption"]
    c["input_binding"]=C.SPEC["typed_metadata_input"]["Root_input_binding"]
    c["current_successful_input"]=C.SPEC["typed_metadata_input"]["current_successful_input"]
    env = {"GITHUB_REPOSITORY": C.SPEC["repository"], "GITHUB_REPOSITORY_ID": str(C.SPEC["repository_id"]),
           "GITHUB_ACTOR_ID": str(C.SPEC["actor_id"]), "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
           "GITHUB_REF": "refs/heads/main", "GITHUB_SHA": "3"*40, "GITHUB_WORKFLOW_SHA": "3"*40,
           "GITHUB_WORKFLOW_REF": C.SPEC["repository"] + "/" + C.SPEC["workflow_path"] + "@refs/heads/main",
           "GITHUB_RUN_ID": "123"}
    payload = {"ref": "refs/heads/main", "before": "1"*40, "after": "3"*40, "created": False,
               "deleted": False, "forced": False, "head_commit": {"id": "3"*40},
               "repository": {"id": C.SPEC["repository_id"], "full_name": C.SPEC["repository"]},
               "sender": {"id": C.SPEC["actor_id"]}}
    return c, env, payload, C.utc("2026-01-01T01:00:00Z")

def input_fixture(files=None):
    control,_,_,_=event_fixture()
    adoption=C.parsed((C.BUNDLE/"metadata-input"/"Root-current95-DATA.json").read_bytes())
    actual=adoption["source_input_files"]
    if files is not None:
        actual=files
    control["current_successful_input"]=actual["composed.manifest.json"]
    binding={"schema":"p196.ledger-append.input-binding.v1",
        "status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT","profile":C.SPEC["profile"],
        "input_kind":"metadata-owner-composition","source_base":C.SPEC["source_base"],
        "source_target":{"commit":C.HEAD,"tree":C.TREE},"execution_authority":None,
        "Root_DATA_adoption":control["input_DATA_adoption"],"source_input_files":actual,
        "metadata_receipts":adoption["metadata_composition"]["source_receipts"],
        "current_successful_input":actual["composed.manifest.json"]}
    return control,binding,adoption

def catalog_fixture(oversize=False):
    original = {name: ("owned " + name + "\n").encode() for name in C.SPEC["legacy_input_transport_contract"]["expected_outputs"]}
    files = {name: C.pin(raw) for name, raw in original.items()}
    transport = legacy_transport_fixture(); contract = C.SPEC["legacy_input_transport_contract"]
    archive_bytes = gzip.compress(b"owned archive representation\n", mtime=0)
    part = {"path": "archive/part-000.gzpart", "offset": 0, "identity": C.pin(archive_bytes)}
    archive_pin = dict(contract["saved_target"]["archive"], git_blob="9"*40)
    catalog = {"schema": contract["source_schema"], "kind": "saved-artifact-recovery-custody",
        "source": transport["source_controller"], "Root_source_adoption": transport["source_root_adoption"],
        "custody_parent": transport["publication_parent"], "saved_target": contract["saved_target"],
        "consumed_original": contract["consumed_original"], "previous_failed_manifest": contract["failed_manifest"],
        "previous_failed_receipt": contract["failed_receipt"], "original_archive_identity": contract["original_archive"],
        "candidate": None, "Root_DATA_acceptance": None, "canonical_gate_acceptance": None, "native_acceptance": None,
        "all_original_members_CRC_and_hash_checked": True, "whole_saved_gzip_inverse": True,
        "saved_archive": {"schema": "p196.saved-recovery.native-custody.v1.saved-archive",
            "compression": "gzip", "original_identity": archive_pin,
            "compressed_identity": C.pin(archive_bytes), "parts": [part], "whole_inverse_verified": True,
            "nested_original_identity": contract["original_archive"]},
        "outputs": files, "original_integration_outputs": {"outputs": files,
            "complete_terminal_member_identity_join": True, "original_wrapper_outcome": "FAILED",
            "canonical_gate_acceptance": None, "native_acceptance": None}, "files": []}
    tree, bodies = {}, {}
    for name, raw in sorted(original.items()):
        path = "outputs/" + name; bodies[path] = raw
        catalog["files"].append({"path": path, "identity": files[name]})
    bodies[part["path"]] = archive_bytes
    catalog["files"].append({"path": part["path"], "identity": part["identity"]})
    for row in catalog["files"]:
        tree[row["path"]] = {"mode": "100644", "git_blob": row["identity"]["git_blob"],
                             "bytes": row["identity"]["bytes"]}
    transport["catalog"] = C.pin(C.encoded(catalog))
    tree["catalog.json"] = {"mode": "100644", "git_blob": transport["catalog"]["git_blob"],
                            "bytes": transport["catalog"]["bytes"]}
    if oversize:
        first = sorted(original)[0]
        bodies["outputs/" + first] = b"x" + bodies["outputs/" + first][1:]
    return transport, catalog, files, tree, bodies, original

def tree_bytes(tree):
    return b"".join((row["mode"] + " blob " + row["git_blob"] + " " + str(row["bytes"])).encode("ascii")
                    + b"\t" + path.encode("utf-8") + b"\0" for path, row in sorted(tree.items()))

def restore_fixture(root, oversize=False):
    transport, catalog, files, tree, bodies, original = catalog_fixture(oversize)
    recovery = {"transport": transport, "outputs": files,
                **C.SPEC["legacy_input_transport_contract"]["observed_records"]}
    selection = {"transport": transport, "files": files, "recovery_DATA": recovery}
    (root / "selection.json").write_bytes(C.encoded(selection))
    (root / "catalog.json").write_bytes(C.encoded(catalog))
    (root / "tree.raw").write_bytes(tree_bytes(tree))
    stream = bytearray()
    for row in sorted(catalog["files"], key=lambda row: row["path"]):
        if row["path"].startswith("archive/"):
            continue
        value = row["identity"]
        stream.extend((value["git_blob"] + " blob " + str(value["bytes"]) + "\n").encode())
        stream.extend(bodies[row["path"]]); stream.extend(b"\n")
    child = types.SimpleNamespace(stdin=io.BytesIO(), stdout=io.BytesIO(stream), returncode=0)
    child.poll = lambda: 0
    child.wait = lambda timeout=None: 0
    child.kill = lambda: None
    args = types.SimpleNamespace(input=str(root / "selection.json"),
        selection_sha256=C.pin(C.encoded(selection))["sha256"], catalog=str(root / "catalog.json"),
        index=str(root / "tree.raw"), repo=str(root), out=str(root / "restored"))
    return args, child, original, files

def phase_fixture(root, exit_code=0):
    label = "01-owned"
    for name, data in (("stdout", b"complete stdout\n"), ("stderr", b"complete stderr\n")):
        (root / (label + "." + name)).write_bytes(data)
    p = {"label": label, "exit_code": exit_code, "spawn_outcome": "PROCESS_RETURNED",
         "stream_complete": True, "overflow": False, "cleanup": {"complete": True, "survivors": [], "errors": []},
         "failure": None if exit_code == 0 else "PROCESS_NONZERO", "status": "PASS" if exit_code == 0 else "FAILED",
         "streams": {n: {"path": str(root / (label + "." + n)),
                         "identity": C.pin((root / (label + "." + n)).read_bytes())}
                     for n in ("stdout", "stderr")}}
    (root / (label + ".result.json")).write_bytes(C.encoded(p))
    return p, label

def original_join_fixture(root):
    folder, bundle = root / "evidence", root / "owned-wire"
    records, diagnostics, probe = folder / "records", folder / "diagnostics", root / "probe"
    for path in (folder, bundle, records, diagnostics, probe):
        path.mkdir()
    contract = copy.deepcopy(C.SPEC["legacy_input_transport_contract"])
    historical = C.parsed((C.BUNDLE / "failed-manifest.json").read_bytes())
    snapshot = historical["original_snapshot"]
    outputs = historical["original_integration_outputs"]
    files = contract["expected_outputs"]
    rows, report_rows, phase_specs = {}, [], []
    for name, passed in (("01-cases-wrapper", True), ("02-cases-post14d", True),
                         ("22-post14d-integration", True), ("23-isolated-clone", True),
                         ("24-isolated-checkout", True), ("25-isolated-baseline", False)):
        std = {"stdout": b"owned complete output\n", "stderr": b"" if passed else b"owned missing baseline\n"}
        value = {"label": name, "exit_code": 0 if passed else 128, "spawn_outcome": "PROCESS_RETURNED",
            "stream_complete": True, "overflow": False, "cleanup": {"complete": True, "survivors": [], "errors": []},
            "failure": None if passed else "PROCESS_NONZERO", "status": "PASS" if passed else "FAILED",
            "streams": {kind: {"path": "/owned/phases/" + name + "." + kind, "identity": C.pin(raw)}
                        for kind, raw in std.items()}}
        for suffix, raw in list(std.items()) + [("result.json", C.encoded(value))]:
            member = "p196-ledger-integration-evidence/phases/" + name + "." + suffix
            local = "report-%03d.bin" % C.REPORTS.index(member)
            value_pin = C.pin(raw)
            rows[member] = {"path": member, "directory": False, "identity": value_pin, "complete_CRC_checked": True}
            report_rows.append({"member": member, "local_file": local, "identity": value_pin})
            (diagnostics / ("%03d.bin" % (len(report_rows)-1))).write_bytes(raw)
            (probe / local).write_bytes(raw)
        phase_specs.append((name, passed))
    for name, value in C.R.EXPECTED_MEMBERS.items():
        rows.setdefault(name, {"path": name, "directory": False, "identity": value, "complete_CRC_checked": True})
    for name, value in files.items():
        path = "p196-ledger-integration-evidence/integration/" + name
        rows[path] = {"path": path, "directory": False, "identity": value, "complete_CRC_checked": True}
    while len(rows) < contract["limits"]["complete_original_files"]:
        name = "owned/" + str(len(rows)) + ".txt"
        rows[name] = {"path": name, "directory": False, "identity": C.pin(b""), "complete_CRC_checked": True}
    phases = [C.phase_join(name, probe, rows, passed) for name, passed in phase_specs]
    _, catalog, _, _, _, _ = catalog_fixture()
    catalog.update(original_snapshot=snapshot, original_integration_outputs=outputs, diagnostics=report_rows)
    failed = {"original_snapshot": snapshot, "original_integration_outputs": outputs, "diagnostics": report_rows}
    for name, body, key in (("failed-manifest.json", C.encoded(failed), "failed_manifest"),
                            ("failed-receipt.json", C.encoded({"owned": True}), "failed_receipt")):
        (records / name).write_bytes(body); (bundle / name).write_bytes(body); contract[key] = C.pin(body)
    inventory = {"schema": "p196-ledger-recovery-members-v1", "source": contract["consumed_original"],
        "archive_identity": contract["original_archive"], "complete": True, "members_executed": False,
        "members": list(rows.values()), "directory": {"member_count": len(rows)},
        "original_snapshot": snapshot, "original_integration_outputs": outputs}
    validation = {"schema": "p196.saved-recovery.native-custody.v1.original-validation",
        "complete": True, "member_inventory_complete": True, "original_archive": contract["original_archive"],
        "original_snapshot": snapshot, "original_integration_outputs": outputs, "phase_custody": phases,
        "outputs": files, "original_wrapper_outcome": "FAILED", "inverse_reexecuted": False,
        "Root_DATA_acceptance": None, "candidate": None, "canonical_gate_acceptance": None, "native_acceptance": None}
    DATA = {}
    for name, value, key in (("original-member-inventory.json", inventory, "original_member_inventory"),
                             ("original-validation.json", validation, "original_validation"),
                             ("saved-archive.json", catalog["saved_archive"], "saved_archive_record")):
        raw = C.encoded(value); (records / name).write_bytes(raw); DATA[key] = C.pin(raw)
    return folder, bundle, contract, catalog, files, DATA, snapshot, outputs


def required_hydration_fixture(test, failure=None, maximum=False):
    """Owned transport model; pre-existing commits initially have no blob custody."""
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp); out=root/"evidence"; out.mkdir()
        private=root/"private"; private.mkdir(); repo=root/"repo"; repo.mkdir()
        bundle=root/"bundle"; (bundle/"profiles").mkdir(parents=True)
        blob="a"*40; tree_id="b"*40
        tree=("100644 blob "+blob+"\towned.txt\0").encode("ascii")
        def selected(name):
            raw=("tree "+tree_id+"\n\nOwned "+name+"\n").encode("ascii")
            sha=C.hashlib.sha1(b"commit "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()
            return {"commit":sha,"tree":tree_id},raw
        roles=["target","source-base","baseline"]
        roles+=["stage-%02d"%i for i in range(8 if maximum else 1)]
        roles+=["metadata-stage-%02d"%i for i in range(4 if maximum else 1)]
        objects={name:selected(name) for name in roles}
        stage_rows=[{"after_commit":objects[n][0]["commit"],"after_tree":tree_id}
                    for n in roles if n.startswith("stage-")]
        if maximum:
            stage_rows.append({"after_commit":objects["target"][0]["commit"],"after_tree":tree_id})
        (bundle/"profiles"/"metadata-input-1281.json").write_bytes(C.encoded({"stages":stage_rows}))
        metadata=dict(C.SPEC["metadata"],
            stage_targets=[objects[n][0] for n in roles if n.startswith("metadata-stage-")],
            body_pins=[dict(pin_fixture(),git_blob=blob,bytes=7)])
        runtime=object.__new__(C.Runtime)
        runtime.repo,runtime.out,runtime.private=repo,out,private
        calls=[]; fetched=set()
        def fake_git(name,args,**options):
            calls.append(("git",name,list(args),dict(options)))
            if name.startswith("probe-"):
                return {"status":"PASS"},b""
            if name.startswith("fetch-"):
                role=name[6:]
                test.assertEqual(args,["fetch","--no-tags","--no-recurse-submodules","--depth=1","--refetch"]+
                    C.hydration_filter(role)+["https://github.com/"+C.SPEC["repository"]+".git",objects[role][0]["commit"]])
                test.assertEqual(options,{"network":True,"seconds":1200})
                fetched.add(role)
                return {"status":"PASS"},b""
            if name.startswith("object-"):
                return {"status":"PASS"},objects[name[7:]][1]
            if name.startswith("complete-tree-"):
                return {"status":"PASS"},tree
            if name=="fixed-head":
                return {},(objects["target"][0]["commit"]+"\n").encode("ascii")
            if name=="fixed-root":
                return {},(tree_id+"\n").encode("ascii")
            test.assertEqual(name,"fixed-clean")
            return {},b""
        def fake_proc(name,args,**options):
            calls.append(("proc",name,list(args),dict(options)))
            role=name[len("readable-blobs-"):]
            request=private/(role+"-object-list.txt")
            test.assertEqual(request.read_bytes(),(blob+"\n").encode("ascii"))
            test.assertEqual(options,{"seconds":300})
            if role not in fetched or (role=="baseline" and failure=="missing"):
                return {},(blob+" missing\n").encode("ascii")
            if role=="baseline" and failure=="wrong-kind":
                return {},(blob+" tree 7\n").encode("ascii")
            if role=="baseline" and failure=="wrong-sha":
                return {},("c"*40+" blob 7\n").encode("ascii")
            if role=="baseline" and failure=="row-count":
                return {},b""
            return {},(blob+" blob 7\n").encode("ascii")
        runtime.git,runtime.proc=fake_git,fake_proc
        changes={"baseline":objects["baseline"][0],"source_base":objects["source-base"][0],"metadata":metadata}
        with mock.patch.object(C,"BUNDLE",bundle),mock.patch.object(C,"HEAD",objects["target"][0]["commit"]),\
             mock.patch.object(C,"TREE",tree_id),mock.patch.dict(C.SPEC,changes):
            if failure is None:
                runtime.required_objects()
                test.assertEqual(fetched,set(roles))
                test.assertFalse(any(name.startswith("probe-") for _,name,_,_ in calls))
                test.assertEqual(len(calls),4*len(roles)+3)
                for role in roles:
                    receipt=C.parsed((out/(role+"-blob-custody.json")).read_bytes())
                    test.assertEqual(receipt["commit"],objects[role][0]["commit"])
                    test.assertEqual(receipt["unique_blobs"],1)
                    test.assertEqual(receipt["complete_batch"],C.pin((blob+" blob 7\n").encode("ascii")))
            else:
                with test.assertRaisesRegex(C.G.Refusal,"ALL_REQUIRED_BASELINE_BLOBS_PRESENT"):
                    runtime.required_objects()
                test.assertFalse((out/"baseline-blob-custody.json").exists())
                test.assertFalse(any(n.startswith("metadata-stage-") for n in fetched))
        return {"roles":roles,"calls":calls}

def local_partial_clone_fixture(test, new_commit):
    """Only tiny owned file:// repositories; all other protocols and lazy fetching disabled."""
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp); remote=root/"remote.git"; client=root/"client"
        remote.mkdir(); client.mkdir()
        program=str(Path(C.shutil.which("git") or "").resolve(strict=True))
        env=C.clean_environment(root,root)
        env.update({"GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
                    "GIT_AUTHOR_DATE":"2020-01-01T00:00:00+0000",
                    "GIT_COMMITTER_DATE":"2020-01-01T00:00:00+0000"})
        test.assertEqual(env["GIT_NO_LAZY_FETCH"],"1")
        count=0
        def git(repo,args,raw=None,ok=True):
            nonlocal count
            count+=1
            test.assertLessEqual(count,36)
            cmd=[program,"-c","core.hooksPath=/dev/null","-c","credential.helper=",
                 "-c","protocol.allow=never","-c","protocol.file.allow=always",
                 "-c","protocol.ext.allow=never","-c","protocol.http.allow=never",
                 "-c","protocol.https.allow=never","-c","gc.auto=0",
                 "-c","user.name=Owned Fixture","-c","user.email=owned@example.invalid",
                 "-c","commit.gpgSign=false"]+args
            result=C.subprocess.run(cmd,cwd=repo,env=env,input=raw,
                stdout=C.subprocess.PIPE,stderr=C.subprocess.PIPE,timeout=10,check=False,close_fds=True)
            test.assertLessEqual(len(result.stdout)+len(result.stderr),65536)
            if ok:
                test.assertEqual(result.returncode,0,result.stderr.decode("utf-8","replace"))
            return result
        git(remote,["init","--bare","--object-format=sha1"])
        git(remote,["config","uploadpack.allowFilter","true"])
        git(remote,["config","uploadpack.allowReachableSHA1InWant","true"])
        git(client,["init","--object-format=sha1"])
        url=remote.as_uri()
        test.assertTrue(url.startswith("file://"))
        git(client,["remote","add","origin",url])
        git(client,["config","remote."+url+".promisor","true"])
        git(client,["config","remote."+url+".partialclonefilter","blob:none"])
        def make_commit(body,parent=None):
            blob=git(remote,["hash-object","-w","--stdin"],body).stdout.strip().decode("ascii")
            tree=git(remote,["mktree"],("100644 blob "+blob+"\towned.txt\n").encode("ascii")).stdout.strip().decode("ascii")
            args=["commit-tree",tree]+(["-p",parent] if parent else [])
            commit=git(remote,args,b"Owned partial-clone fixture\n").stdout.strip().decode("ascii")
            git(remote,["update-ref","refs/heads/owned",commit])
            return commit,blob,body
        commit,blob,body=make_commit(b"Owned first complete blob\n")
        git(client,["fetch","--no-tags","--no-recurse-submodules","--depth=1","--filter=blob:none",url,commit])
        test.assertEqual(git(client,["config","--get","remote."+url+".partialclonefilter"]).stdout.strip(),b"blob:none")
        if new_commit:
            commit,blob,body=make_commit(b"Owned second complete blob\n",commit)
            git(client,["fetch","--no-tags","--no-recurse-submodules","--depth=1",url,commit])
        git(client,["cat-file","-e",commit+"^{commit}"])
        request=(blob+"\n").encode("ascii")
        check=["cat-file","--batch-check=%(objectname) %(objecttype) %(objectsize)"]
        before=git(client,check,request).stdout
        test.assertEqual(before,(blob+" missing\n").encode("ascii"))
        git(client,["fetch","--no-tags","--no-recurse-submodules","--depth=1","--refetch"]+
            C.hydration_filter("baseline")+[url,commit])
        after=git(client,check,request).stdout
        test.assertEqual(after,(blob+" blob "+str(len(body))+"\n").encode("ascii"))
        test.assertEqual(git(client,["cat-file","blob",blob]).stdout,body)
        test.assertEqual(env["GIT_NO_LAZY_FETCH"],"1")
        test.assertLessEqual(count,36)


class BoundaryCases(unittest.TestCase):
    def test01_inert_or_wrong_input_control_refuses(self):
        c, env, event, now = event_fixture()
        self.assertEqual(C.current_scope(c, env, event, now)["attempt"], 1)
        for key in ("input_binding", "input_DATA_adoption", "current_successful_input", "authority"):
            bad = copy.deepcopy(c); bad[key] = None
            with self.assertRaises(C.G.Refusal): C.current_scope(bad, env, event, now)
        for key, value in (("status", "INERT_SOURCE_ONLY"), ("native_commands", 1), ("later_intake_included", False)):
            bad = copy.deepcopy(c); bad[key] = value
            with self.assertRaises(C.G.Refusal): C.current_scope(bad, env, event, now)

    def test02_complete_combined_table_and_all_nine_stages(self):
        # The earlier nine stages are successful input history; this run selects exactly one A stage.
        A=C.load_module(C.BUNDLE/"append_metadata_input.py","owned_fixed1281_append_case")
        I,_,_=A.load_libraries(C.BUNDLE)
        raw=(C.BUNDLE/"tables"/"metadata-input-1281.json").read_bytes()
        profile=C.parsed((C.BUNDLE/"profiles"/"metadata-input-1281.json").read_bytes())
        table=A.selected_table(I,profile,raw)
        self.assertEqual([r["added"] for r in table["stages"]],[1281])
        self.assertEqual(len(table["new_files"]),1281)
        self.assertEqual((table["counts"]["modified"],table["counts"]["deleted"]),(0,0))
        self.assertEqual(table["source_base"],C.SPEC["source_base"])
        self.assertEqual(table["source_target"],{"commit":C.HEAD,"tree":C.TREE})
        bad=copy.deepcopy(table);bad["stages"][0]["before_commit"]="f"*40
        bp=copy.deepcopy(profile);bp["stages"]=bad["stages"]
        br=C.encoded(bad);bp["table"]=C.pin(br);bp["continuation_key"]="accepted_intake_append_"+bp["table"]["git_blob"]
        with self.assertRaises(A.Refusal):A.selected_table(I,bp,br)

    def test03_catalog_only_exact_eight_files(self):
        t, c, f, tree, _, _ = catalog_fixture()
        contract = dict(C.SPEC["legacy_input_transport_contract"], expected_outputs=f)
        with mock.patch.object(C,"transport_scope",legacy_transport_scope_fixture()), \
             mock.patch.dict(C.SPEC, {"input_transport_contract": contract,"input_files":list(contract["expected_outputs"])}):
            self.assertEqual(len(C.selected_custody_files(c, t, f, tree)), 8)
            for name in f:
                bad = dict(f); del bad[name]
                with self.assertRaises(C.G.Refusal): C.selected_custody_files(c, t, bad, tree)
            bad = copy.deepcopy(c); bad["files"].append(copy.deepcopy(bad["files"][0]))
            with self.assertRaises(C.G.Refusal): C.selected_custody_files(bad, t, f, tree)
            bad = copy.deepcopy(c); bad["candidate"] = {"commit": "6"*40}
            with self.assertRaises(C.G.Refusal): C.selected_custody_files(bad, t, f, tree)
            bad = copy.deepcopy(c); bad["outputs"]["integrated.manifest.json"] = pin_fixture()
            with self.assertRaises(C.G.Refusal): C.selected_custody_files(bad, t, f, tree)

    def test04_catalog_part_offsets_and_tree_identity(self):
        t, c, f, tree, _, _ = catalog_fixture()
        contract = dict(C.SPEC["legacy_input_transport_contract"], expected_outputs=f)
        with mock.patch.object(C,"transport_scope",legacy_transport_scope_fixture()), \
             mock.patch.dict(C.SPEC, {"input_transport_contract": contract,"input_files":list(contract["expected_outputs"])}):
            for kind in ("offset", "blob", "mode", "path", "complete"):
                bad, bt = copy.deepcopy(c), copy.deepcopy(tree)
                part = bad["saved_archive"]["parts"][0]
                if kind == "offset": part["offset"] = 1
                if kind == "blob": bt[part["path"]]["git_blob"] = "0"*40
                if kind == "mode": bt[part["path"]]["mode"] = "120000"
                if kind == "path": part["path"] = "../escape"
                if kind == "complete": bad["whole_saved_gzip_inverse"] = False
                with self.assertRaises(C.G.Refusal): C.selected_custody_files(bad, t, f, bt)
            extra = dict(tree, unexpected={"mode": "100644", "git_blob": "0"*40, "bytes": 0})
            with self.assertRaises(C.G.Refusal): C.selected_custody_files(c, t, f, extra)
        self.assertEqual(C.custody_tree_rows(tree_bytes(tree)), tree)
        with self.assertRaises(C.G.Refusal): C.custody_tree_rows(tree_bytes(tree).rstrip(b"\0"))

    def test05_missing_or_false_successful_DATA_refuses(self):
        control,binding,adoption=input_fixture()
        self.assertEqual(C.successful_input_scope(control,binding,adoption),binding["source_input_files"])
        reordered=dict(reversed(list(adoption.items())))
        self.assertEqual(C.successful_input_scope(control,binding,reordered),binding["source_input_files"])
        for field,value in (("status","FAILED"),("actual_source_process_exit",0.0),
                ("actual_source_process_exit",1),
                ("actual_source_process_exit",False),("actual_source_process_complete",False),
                ("native_acceptance",True),("source_program",pin_fixture()),("input_kind","post14d")):
            bad=copy.deepcopy(adoption);bad[field]=value
            with self.assertRaises(C.G.Refusal):C.successful_input_scope(control,binding,bad)
        for field,value in (("execution_authority",{"enabled":True}),("input_kind","ledger-append"),
                ("current_successful_input",pin_fixture())):
            bad=copy.deepcopy(binding);bad[field]=value
            with self.assertRaises(C.G.Refusal):C.successful_input_scope(control,bad,adoption)
        bad=copy.deepcopy(control);bad["input_DATA_adoption"]=pin_fixture()
        with self.assertRaises(C.G.Refusal):C.successful_input_scope(bad,binding,adoption)
        for name in binding["source_input_files"]:
            bad=copy.deepcopy(binding);del bad["source_input_files"][name]
            with self.assertRaises(C.G.Refusal):C.successful_input_scope(control,bad,adoption)
        self.assertFalse(adoption["preservation"]["registration_rerun_authorized"])
        self.assertEqual(adoption["metadata_composition"]["owned_cases"]["total"],95)
        self.assertEqual(adoption["metadata_composition"]["git_custody"]["candidate"]["ordered_parents"],
                         [C.SPEC["source_base"]["commit"]])

    def test06_whole_gzip_inverse_and_original_identity(self):
        # The saved archive inverse remains an authenticated recovery record; raw files are read here.
        with tempfile.TemporaryDirectory() as d:
            args, child, original, files = restore_fixture(Path(d))
            contract = dict(C.SPEC["legacy_input_transport_contract"], expected_outputs=files)
            with mock.patch.object(C,"transport_scope",legacy_transport_scope_fixture()), \
                 mock.patch.dict(C.SPEC, {"input_transport_contract": contract,"input_files":list(contract["expected_outputs"])}), \
                 mock.patch.object(C.subprocess, "Popen", return_value=child), \
                 mock.patch.object(C, "recovery_evidence_join", return_value={"complete": True}) as joined:
                self.assertEqual(C.restore_input(args), 0)
                joined.assert_called_once()
            root = Path(args.out)
            value = C.parsed((root / "restoration.json").read_bytes())
            self.assertTrue(value["complete"])
            self.assertFalse(value["archive_reinflated_here"])
            self.assertIsNone(value["source_candidate"])
            for name, raw in original.items():
                self.assertEqual((root / "export" / name).read_bytes(), raw)
        with tempfile.TemporaryDirectory() as d:
            args, child, _, files = restore_fixture(Path(d), oversize=True)
            contract = dict(C.SPEC["legacy_input_transport_contract"], expected_outputs=files)
            with mock.patch.object(C,"transport_scope",legacy_transport_scope_fixture()), \
                 mock.patch.dict(C.SPEC, {"input_transport_contract": contract,"input_files":list(contract["expected_outputs"])}), \
                 mock.patch.object(C.subprocess, "Popen", return_value=child), \
                 mock.patch.object(C, "recovery_evidence_join") as joined:
                with self.assertRaisesRegex(C.G.Refusal, "WHOLE_LOCAL_RAW_IDENTITY"): C.restore_input(args)
                joined.assert_not_called()
            self.assertFalse(C.parsed((Path(args.out) / "restoration.json").read_bytes())["complete"])
        with tempfile.TemporaryDirectory() as d:
            args, child, _, files = restore_fixture(Path(d))
            contract = dict(C.SPEC["legacy_input_transport_contract"], expected_outputs=files)
            with mock.patch.object(C,"transport_scope",legacy_transport_scope_fixture()), \
                 mock.patch.dict(C.SPEC, {"input_transport_contract": contract,"input_files":list(contract["expected_outputs"])}), \
                 mock.patch.object(C.subprocess, "Popen", return_value=child), \
                 mock.patch.object(C, "recovery_evidence_join", side_effect=C.R.Stop("OWNED_ORIGINAL_PHASE_FAILURE")):
                with self.assertRaisesRegex(C.G.Refusal, "ORIGINAL_RECOVERY:OWNED_ORIGINAL_PHASE_FAILURE"):
                    C.restore_input(args)

    def test07_failed_append_has_specific_custody(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            value = {"schema": "p196.ledger-append.failure.v1", "status": "FAILED",
                "stage": "insertion-only-ledger-append", "exception_type": "Refusal",
                "message": "BASELINE_OWNER_COLLISION", "native_commands": 0, "refs_changed": False,
                "current_acceptance": None}
            (folder / "failure.json").write_bytes(C.encoded(value))
            self.assertEqual(C.append_failure_details(folder)["complete_record"], value)
            value["current_acceptance"] = True
            (folder / "failure.json").write_bytes(C.encoded(value))
            with self.assertRaises(C.G.Refusal): C.append_failure_details(folder)
        namespace = {}
        body = "def owned_failure():\n    path = 'research/owned/example.json'\n    token = 'excluded secret'\n    raise ValueError('OWNED_PATH_FAILURE')\n"
        exec(compile(body, str(C.BUNDLE / "append_accepted_ledger.py"), "exec"), namespace)
        try:
            namespace["owned_failure"]()
        except ValueError as exc:
            record = C.helper_failure_context(exc, types.SimpleNamespace(STATE={"stage": "owned"}))
        self.assertEqual(record["frames"][-1]["selected_locals"]["path"], "research/owned/example.json")
        self.assertNotIn("token", record["frames"][-1]["selected_locals"])
        self.assertFalse(record["predicate_changed"])

    def test08_single_final_map_and227_approvals(self):
        self.assertTrue(C.unchanged_single_path(b"M\0" + C.MANIFEST.encode() + b"\0"))
        for raw in (b"", b"A\0" + C.MANIFEST.encode() + b"\0",
                    b"M\0other.json\0", b"M\0" + C.MANIFEST.encode() + b"\0A\0extra\0"):
            with self.assertRaises(C.G.Refusal): C.unchanged_single_path(raw)
        receipt = (C.BUNDLE / "preservation_changes.json").read_bytes()
        self.assertEqual(C.pin(receipt), C.SPEC["bundle_files"]["preservation_changes.json"])
        self.assertEqual(len(C.parsed(receipt)["changes"]), 227)

    def test09_expired_or_second_attempt_authority_refuses(self):
        c, env, event, now = event_fixture()
        for field, value in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_EVENT_NAME", "workflow_dispatch"),
                             ("GITHUB_REF", "refs/heads/other")):
            bad = dict(env); bad[field] = value
            with self.assertRaises(C.G.Refusal): C.current_scope(c, bad, event, now)
        with self.assertRaises(C.G.Refusal):
            C.current_scope(c, env, event, C.utc("2026-01-01T03:00:00Z"))
        bad = copy.deepcopy(event); bad["forced"] = True
        with self.assertRaises(C.G.Refusal): C.current_scope(c, env, bad, now)

    def test10_only_fresh_measured_custody_publication(self):
        a = authority_fixture()
        self.assertEqual(C.publication_ref(a), a["custody_ref"])
        for field, value in (("custody_expected_old", "1"*40), ("custody_push_limit", 2),
                             ("main_updates", 1), ("validation_ref_updates", 1),
                             ("existing_ref_rewrites", 1)):
            bad = copy.deepcopy(a); bad[field] = value
            with self.assertRaises(C.G.Refusal): C.publication_ref(bad)
        bad = copy.deepcopy(a); bad["publication_base"]["ref"] = "refs/heads/main"
        with self.assertRaises(C.G.Refusal): C.publication_ref(bad)
        self.assertTrue(C.measured_fit(80000000, 90000000, 10000000))
        for values in ((C.LIMITS["publication_blob_bytes"]+1, 1, 1),
                       (1, C.LIMITS["publication_new_bytes"]+1, 1),
                       (1, 1, C.LIMITS["pack_bytes"]+1)):
            with self.assertRaises(C.G.Refusal): C.measured_fit(*values)

    def test11_complete_phase_streams_and_nonzero_gate(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d); phase, label = phase_fixture(folder, 1)
            self.assertFalse(C.phase_custody(phase, folder, label))
            for kind in ("cleanup", "stream", "pass"):
                bad = copy.deepcopy(phase)
                if kind == "cleanup": bad["cleanup"]["complete"] = False
                if kind == "stream": bad["stream_complete"] = False
                if kind == "pass": bad["status"] = "PASS"
                with self.assertRaises(C.G.Refusal): C.phase_custody(bad, folder, label)
            (folder / (label + ".stderr")).write_bytes(b"changed")
            with self.assertRaises(C.G.Refusal): C.phase_custody(phase, folder, label)

    def test12_limits_and_future_fields_stay_finite(self):
        self.assertEqual(C.SPEC["append_case_count"], 52)
        self.assertEqual(C.SPEC["extension_policy"]["maximum_stages"], 16)
        self.assertIsNone(C.SPEC["extension_policy"]["next_table"])
        self.assertLessEqual(C.SPEC["target"]["derived_files"], C.LIMITS["inventory_rows"])
        receipt = {"native_commands": 0, "full_generation": None, "final_context_acceptance": None}
        self.assertTrue(C.exact_context_fields(receipt))
        for key in receipt:
            bad = dict(receipt); bad[key] = 1
            with self.assertRaises(C.G.Refusal): C.exact_context_fields(bad)
        with self.assertRaises(C.G.Refusal): C.transport_scope(None)
        bad = transport_fixture(); bad["ref"] = "refs/heads/main"
        with self.assertRaises(C.G.Refusal): C.transport_scope(bad)

    def test13_isolated_clone_receives_exact_baseline_before_gates(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d); out = root / "evidence"; out.mkdir()
            private = root / "private"; private.mkdir(); clone = root / "clone"; clone.mkdir()
            blob = "a"*40
            tree = ("100644 blob " + blob + "\towned.txt\0").encode("ascii")
            commit_raw = ("tree " + "b"*40 + "\nauthor Owned <owned@example.invalid> 0 +0000\n"
                          "committer Owned <owned@example.invalid> 0 +0000\n\nOwned fixture\n").encode("ascii")
            sha = C.hashlib.sha1(b"commit " + str(len(commit_raw)).encode("ascii") + b"\0" + commit_raw).hexdigest()
            selected = {"commit": sha, "tree": "b"*40}
            checked = (blob + " blob 7\n").encode("ascii")
            (out / "baseline-commit.raw").write_bytes(commit_raw)
            (out / "baseline-tree.raw").write_bytes(tree)
            (out / "baseline-blob-custody.json").write_bytes(C.encoded({
                "commit": sha, "tree": "b"*40, "unique_blobs": 1, "complete_batch": C.pin(checked)}))
            (private / "baseline-object-list.txt").write_text(blob + "\n", encoding="ascii")
            hydrated = {"value": False}
            runtime = object.__new__(C.Runtime)
            runtime.out, runtime.private = out, private
            runtime.save = mock.Mock()
            def fake_git(name, args, **options):
                self.assertEqual(options["repo"], clone)
                if name == "isolated-baseline-hydrate":
                    self.assertEqual(args[-1], sha)
                    self.assertTrue(options["network"])
                    self.assertIn("--no-write-fetch-head", args)
                    hydrated["value"] = True
                    return {"label": "owned-baseline-fetch"}, b""
                self.assertTrue(hydrated["value"])
                if name == "isolated-baseline-object":
                    return {}, commit_raw
                self.assertEqual(name, "isolated-baseline-complete-tree")
                return {}, tree
            runtime.git = fake_git
            runtime.proc = mock.Mock(return_value=({}, checked))
            with mock.patch.dict(C.SPEC, {"baseline": selected}), mock.patch.dict(C.STATE, clear=True):
                runtime.hydrate_isolated_baseline(clone)
                receipt = C.parsed((out / "isolated-baseline-custody.json").read_bytes())
                self.assertTrue(receipt["all_required_objects_present"])
                self.assertFalse(receipt["gate_predicates_changed"])
                self.assertIsNone(receipt["native_acceptance"])
                self.assertIn(str(clone), runtime.proc.call_args.args[1])
                runtime.save.assert_called_once()

    def test14_isolated_baseline_wrong_object_or_missing_blob_refuses(self):
        for failure in ("commit", "tree", "blobs"):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as d:
                root = Path(d); out = root / "evidence"; out.mkdir()
                private = root / "private"; private.mkdir(); clone = root / "clone"; clone.mkdir()
                blob = "a"*40
                tree = ("100644 blob " + blob + "\towned.txt\0").encode("ascii")
                commit_raw = ("tree " + "b"*40 + "\n\nOwned\n").encode("ascii")
                sha = C.hashlib.sha1(b"commit " + str(len(commit_raw)).encode("ascii") + b"\0" + commit_raw).hexdigest()
                checked = (blob + " blob 7\n").encode("ascii")
                (out / "baseline-commit.raw").write_bytes(commit_raw)
                (out / "baseline-tree.raw").write_bytes(tree)
                (out / "baseline-blob-custody.json").write_bytes(C.encoded({
                    "commit": sha, "tree": "b"*40, "unique_blobs": 1, "complete_batch": C.pin(checked)}))
                runtime = object.__new__(C.Runtime)
                runtime.out, runtime.private = out, private
                runtime.save = mock.Mock()
                def fake_git(name, args, **options):
                    if name == "isolated-baseline-hydrate":
                        return {"label": "owned-baseline-fetch"}, b""
                    if name == "isolated-baseline-object":
                        return {}, commit_raw + (b"changed" if failure == "commit" else b"")
                    return {}, tree + (b"changed" if failure == "tree" else b"")
                runtime.git = fake_git
                runtime.proc = mock.Mock(return_value=({}, b"missing\n" if failure == "blobs" else checked))
                with mock.patch.dict(C.SPEC, {"baseline": {"commit": sha, "tree": "b"*40}}):
                    with self.assertRaises(C.G.Refusal):
                        runtime.hydrate_isolated_baseline(clone)
                self.assertFalse((out / "isolated-baseline-custody.json").exists())
                runtime.save.assert_not_called()

    def test15_metadata_blob_above_prior_cap_retains_whole_identity(self):
        raw = b"owned-boundary\n" + b"x" * (8388609 - len(b"owned-boundary\n"))
        expected = C.pin(raw)
        wire = C.encoded({"encoding": "base64", "sha": expected["git_blob"],
                          "size": expected["bytes"], "content": C.base64.b64encode(raw).decode("ascii")})
        self.assertGreater(len(raw), 8388608)
        self.assertLessEqual(len(raw), C.LIMITS["metadata_file_bytes"])
        self.assertLessEqual(len(wire), C.LIMITS["response_bytes"])
        class Response(io.BytesIO):
            status = 200
            headers = {"Content-Encoding": "identity", "x-github-request-id": "owned-fixture"}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            runtime = object.__new__(C.ReadAPI)
            runtime.root, runtime.requests, runtime.bytes = root, 0, 0
            runtime.deadline = C.time.monotonic() + 300
            runtime.opener = mock.Mock()
            runtime.opener.open.return_value = Response(wire)
            destination = root / "selected-body.bin"
            with mock.patch.dict(C.os.environ, {"GH_TOKEN": "owned-no-network-token"}):
                actual = runtime.blob(expected, destination)
            self.assertEqual(actual, raw)
            self.assertEqual(destination.read_bytes(), raw)
            self.assertEqual((root / "git-blob-001.body").read_bytes(), wire)
            self.assertEqual(runtime.requests, 1)
            self.assertEqual(runtime.bytes, len(wire))
            runtime.opener.open.assert_called_once()

    def test16_metadata_and_response_overflow_refuse_before_publication(self):
        class Response(io.BytesIO):
            status = 200
            headers = {"Content-Encoding": "identity", "x-github-request-id": "owned-fixture"}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            runtime = object.__new__(C.ReadAPI)
            runtime.root, runtime.requests, runtime.bytes = root, 0, 0
            runtime.deadline = C.time.monotonic() + 300
            runtime.opener = mock.Mock()
            destination = root / "must-not-exist.bin"
            oversized = dict(pin_fixture(), bytes=C.LIMITS["metadata_file_bytes"] + 1)
            with self.assertRaisesRegex(C.G.Refusal, "PIN_SIZE"):
                runtime.blob(oversized, destination)
            runtime.opener.open.assert_not_called()
            self.assertEqual(runtime.requests, 0)
            self.assertFalse(destination.exists())
            runtime.opener.open.return_value = Response(b"x" * (C.LIMITS["response_bytes"] + 1))
            with mock.patch.dict(C.os.environ, {"GH_TOKEN": "owned-no-network-token"}):
                with self.assertRaisesRegex(C.G.Refusal, "READ_RESPONSE_CAP"):
                    runtime.blob(pin_fixture(), destination)
            runtime.opener.open.assert_called_once()
            self.assertEqual(runtime.requests, 1)
            self.assertEqual(runtime.bytes, 0)
            self.assertFalse(destination.exists())
            self.assertFalse((root / "git-blob-001.body").exists())

    def test17_final_metadata_ledger_bound_refuses_before_Git(self):
        self.assertEqual(C.LIMITS["publication_blob_bytes"], 100663296)
        self.assertGreater(C.SPEC["measured_source_capacity"]["input_plus_new_files_insertion"], 90000000)
        self.assertLess(C.LIMITS["publication_blob_bytes"], 100 * 1024 * 1024)
        with tempfile.TemporaryDirectory() as temp:
            runtime = object.__new__(C.Runtime)
            runtime.out = Path(temp)
            runtime.git = mock.Mock()
            value = dict(pin_fixture(), bytes=C.LIMITS["publication_blob_bytes"] + 1)
            plan = {"base_commit": C.FINAL_HEAD, "base_tree": C.FINAL_TREE,
                    "ordered_parents": [C.FINAL_HEAD], "actual_commit": None,
                    "actual_tree_created": False, "authority": None,
                    "native_acceptance": None, "operation": {"action": "M", "path": C.MANIFEST,
                    "mode": "100644", "before": pin_fixture(), "after": value}}
            with mock.patch.object(C, "file_pin", return_value=value):
                with self.assertRaisesRegex(C.G.Refusal, "LEDGER_GIT_BLOB_FIT"):
                    runtime.candidate(plan, {})
            runtime.git.assert_not_called()

    def test18_A_only_plan_cannot_be_the_final_metadata_candidate(self):
        runtime=object.__new__(C.Runtime);runtime.git=mock.Mock()
        prior=C.SPEC["source_base"]
        plan={"base_commit":prior["commit"],"base_tree":prior["tree"],"ordered_parents":[prior["commit"]],
              "actual_commit":None,"actual_tree_created":False}
        self.assertEqual(C.HEAD,C.FINAL_HEAD)
        self.assertNotEqual(prior["commit"],C.FINAL_HEAD)
        with self.assertRaisesRegex(C.G.Refusal,"INERT_EXACT_CANDIDATE_PLAN"):
            runtime.candidate(plan,{})
        runtime.git.assert_not_called()

    def test19_genuine_scope_must_select_exact_metadata_target_and_owner(self):
        control,env,payload,now=event_fixture()
        C.current_scope(control,env,payload,now)
        for field in ("input_metadata_DATA","input_metadata_producer_SOURCE","input_DATA_adoption"):
            bad=copy.deepcopy(control);bad[field]=None
            with self.assertRaises(C.G.Refusal):C.current_scope(bad,env,payload,now)
        for name in ("metadata_owner_binding","metadata_owner_report","metadata_owner_admission"):
            bad=copy.deepcopy(control);bad[name]=pin_fixture()
            with self.assertRaisesRegex(C.G.Refusal,"NO_NEW_REGISTRATION_OR_FOUR_METADATA_COMPOSITION"):
                C.current_scope(bad,env,payload,now)
        bad=copy.deepcopy(control);bad["authority"]["input_metadata_DATA"]=pin_fixture()
        with self.assertRaisesRegex(C.G.Refusal,"AUTHORITY_EXACT_CURRENT95_INPUT_SCOPE"):
            C.current_scope(bad,env,payload,now)

    def test20_isolated_metadata_hydration_and_complete_object_refusals(self):
        for failure in (None, "commit", "tree", "blobs"):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as temp:
                root = Path(temp); out = root / "evidence"; out.mkdir()
                private = root / "private"; private.mkdir(); clone = root / "clone"; clone.mkdir()
                blob = "a"*40; parents = ["c"*40, "d"*40]
                tree = ("100644 blob " + blob + "\towned.txt\0").encode("ascii")
                commit_raw = ("tree " + "b"*40 + "\nparent " + parents[0] +
                              "\nparent " + parents[1] + "\n\nOwned metadata fixture\n").encode("ascii")
                sha = C.hashlib.sha1(b"commit " + str(len(commit_raw)).encode("ascii") +
                                    b"\0" + commit_raw).hexdigest()
                selected = {"commit": sha, "tree": "b"*40}
                checked = (blob + " blob 7\n").encode("ascii")
                (out / "target-commit.raw").write_bytes(commit_raw)
                (out / "target-tree.raw").write_bytes(tree)
                (out / "target-blob-custody.json").write_bytes(C.encoded({
                    "commit": sha, "tree": "b"*40, "complete_batch": C.pin(checked)}))
                (private / "target-object-list.txt").write_text(blob + "\n", encoding="ascii")
                runtime = object.__new__(C.Runtime)
                runtime.out, runtime.private = out, private
                fetched = {"complete": False}
                def fake_git(name, args, **options):
                    self.assertEqual(options["repo"], clone)
                    if name == "isolated-metadata-hydrate":
                        self.assertEqual(args[-1], sha)
                        self.assertIn("--filter=blob:limit=131072", args)
                        self.assertIn("--no-write-fetch-head", args)
                        self.assertTrue(options["network"]); fetched["complete"] = True
                        return {}, b""
                    self.assertTrue(fetched["complete"])
                    if name == "isolated-metadata-object":
                        return {}, commit_raw + (b"changed" if failure == "commit" else b"")
                    self.assertEqual(name, "isolated-metadata-complete-tree")
                    return {}, tree + (b"changed" if failure == "tree" else b"")
                runtime.git = fake_git
                runtime.proc = mock.Mock(return_value=({}, b"missing\n" if failure == "blobs" else checked))
                with mock.patch.dict(C.SPEC, {"metadata": {"source_target": selected,
                                                          "final_ordered_parents": parents}}):
                    if failure is None:
                        runtime.hydrate_isolated_metadata_target(clone)
                        receipt = C.parsed((out / "isolated-metadata-custody.json").read_bytes())
                        self.assertTrue(receipt["all_required_objects_present"])
                        self.assertFalse(receipt["source_checkout_mutated"])
                        self.assertEqual(receipt["ordered_parents"], parents)
                        self.assertIn(str(clone), runtime.proc.call_args.args[1])
                    else:
                        with self.assertRaises(C.G.Refusal):
                            runtime.hydrate_isolated_metadata_target(clone)
                        self.assertFalse((out / "isolated-metadata-custody.json").exists())

    def test21_filtered_stage_hydration_retains_complete_blob_domain(self):
        a, b, small, unexpected = "a"*40, "b"*40, "c"*40, "d"*40
        self.assertEqual(C.hydration_filter("source-base"), ["--filter=blob:none"])
        self.assertEqual(C.hydration_filter("stage-02"), ["--filter=blob:none"])
        self.assertEqual(C.hydration_filter("metadata-stage-03"), ["--filter=blob:limit=131072"])
        self.assertEqual(C.hydration_filter("baseline"), ["--no-filter"])
        self.assertEqual(C.hydration_filter("target"), ["--no-filter"])
        with self.assertRaises(C.G.Refusal):
            C.hydration_filter("unselected")
        self.assertTrue(C.hydration_domain("stage-02", [a], {a, b}))
        with self.assertRaisesRegex(C.G.Refusal, "ADDITIONS_STAGE_BLOBS_ALREADY_IN_TARGET"):
            C.hydration_domain("stage-02", [a, unexpected], {a, b})
        selected = dict(C.SPEC["metadata"], body_pins=[dict(pin_fixture(), git_blob=small, bytes=131072)])
        with mock.patch.dict(C.SPEC, {"metadata": selected}):
            self.assertTrue(C.hydration_domain("metadata-stage-03", [a, small], {a, b}))
            with self.assertRaisesRegex(C.G.Refusal, "ONLY_EXACT_SMALL_METADATA_BLOBS"):
                C.hydration_domain("metadata-stage-03", [a, unexpected], {a, b})
            selected["body_pins"][0]["bytes"] += 1
            with self.assertRaisesRegex(C.G.Refusal, "ONLY_EXACT_SMALL_METADATA_BLOBS"):
                C.hydration_domain("metadata-stage-03", [a, small], {a, b})

    def test22_exact130_phase_boundary_stops_before_the_next_command(self):
        with tempfile.TemporaryDirectory() as temp:
            folder=Path(temp);phase,_=phase_fixture(folder)
            label="130-owned"
            phase["label"]=label
            for name,raw in (("stdout",b"complete stdout\n"),("stderr",b"complete stderr\n")):
                path=folder/(label+"."+name);path.write_bytes(raw)
                phase["streams"][name]={"path":str(path),"identity":C.pin(raw)}
            (folder/(label+".result.json")).write_bytes(C.encoded(phase))
            runtime=object.__new__(C.Runtime)
            runtime.phase_number=129
            runtime.repo=runtime.out=runtime.phases=folder
            runtime.deadline=C.time.monotonic()+60
            runtime.save=mock.Mock()
            runtime.driver=types.SimpleNamespace(run_process=mock.Mock(return_value=phase))
            with mock.patch.dict(C.STATE,{"phases":[]},clear=True):
                actual,stdout=runtime.proc("owned",["owned-not-executed"],seconds=1)
                self.assertEqual(actual,phase)
                self.assertEqual(stdout,b"complete stdout\n")
                self.assertEqual(runtime.phase_number,130)
                with self.assertRaisesRegex(C.G.Refusal,"BOUNDED_COMMAND_COUNT"):
                    runtime.proc("unselected-next",["owned-not-executed"],seconds=1)
            runtime.driver.run_process.assert_called_once()

    def test23_exact_bootstrap47_requests_and_48th_refusal(self):
        import importlib.util
        import os
        with tempfile.TemporaryDirectory() as temp:
            bootstrap_path=C.BUNDLE.parent/"bootstrap.py"
            loader=importlib.util.spec_from_file_location("_owned_source_bootstrap",bootstrap_path)
            bootstrap=importlib.util.module_from_spec(loader)
            with mock.patch.dict(os.environ,{"RUNNER_TEMP":temp,"GH_TOKEN":"owned-no-network-token"}):
                loader.loader.exec_module(bootstrap)
                class Response(io.BytesIO):
                    status=200
                    headers={"Content-Encoding":"identity","x-github-request-id":"owned-fixture"}
                opener=mock.Mock()
                opener.open.side_effect=lambda *args,**kwargs:Response(b"{}\n")
                expected=len(C.SPEC["bundle_files"])+3+1+3+2-3
                self.assertEqual(expected,47)
                self.assertEqual(bootstrap.MAX_GETS,expected)
                with mock.patch.object(bootstrap.urllib.request,"build_opener",return_value=opener):
                    for _ in range(expected):
                        self.assertEqual(bootstrap.get("/repos/taco-jpg/p196-algorithm/git/blobs/"+"a"*40),{})
                    with self.assertRaisesRegex(ValueError,"EXACT_ORDINARY_GIT_PATH"):
                        bootstrap.get("/repos/taco-jpg/p196-algorithm/git/blobs/"+"b"*40)
                self.assertEqual(bootstrap.REQUESTS,47)
                self.assertEqual(opener.open.call_count,47)
                self.assertEqual(len(list(bootstrap.WIRE.glob("source-get-*.json"))),47)
                source={"inline_bundle":{n:{"identity":C.pin(b"owned\n"),"complete_utf8":"owned\n"}
                    for n in ("integration_controller.py","runtime-spec.json","test_integration_controller.py")}}
                with mock.patch.object(bootstrap,"blob",side_effect=AssertionError("No provider for authenticated inline bodies")):
                    for name in source["inline_bundle"]:
                        self.assertEqual(bootstrap.bundle_body(source,name,C.pin(b"owned\n")),b"owned\n")
                    bad=copy.deepcopy(source);bad["inline_bundle"]["runtime-spec.json"]["complete_utf8"]+="changed"
                    with self.assertRaisesRegex(ValueError,"INLINE_WHOLE_OPERATIVE_IDENTITY"):
                        bootstrap.bundle_body(bad,"runtime-spec.json",C.pin(b"owned\n"))
                    bad=copy.deepcopy(source);bad["inline_bundle"].pop("runtime-spec.json")
                    with self.assertRaisesRegex(ValueError,"EXACT_THREE_INLINE_OPERATIVE_FILES"):
                        bootstrap.bundle_body(bad,"integration_controller.py",C.pin(b"owned\n"))

    def test24_present_commits_are_rehydrated_before_blob_custody(self):
        result=required_hydration_fixture(self)
        self.assertEqual(len(result["roles"]),5)

    def test25_missing_or_malformed_complete_batches_still_refuse(self):
        for failure in ("missing","wrong-kind","wrong-sha","row-count"):
            with self.subTest(failure=failure):
                required_hydration_fixture(self,failure=failure)

    def test26_real_git_inherited_filter_on_new_baseline_is_overridden(self):
        local_partial_clone_fixture(self,new_commit=True)

    def test27_real_git_present_partial_commit_is_fully_refetched(self):
        local_partial_clone_fixture(self,new_commit=False)

    def test28_isolated_baseline_and_metadata_fetches_force_rehydration(self):
        original=C.Runtime.git
        captured=[]
        def capture(runtime,name,args,**options):
            captured.append((name,list(args),dict(options)))
            raise RuntimeError("OWNED_FETCH_STOP")
        with tempfile.TemporaryDirectory() as temp,mock.patch.object(C.Runtime,"git",capture):
            runtime=object.__new__(C.Runtime); clone=Path(temp)
            with self.assertRaisesRegex(RuntimeError,"OWNED_FETCH_STOP"):
                runtime.hydrate_isolated_baseline(clone)
            with self.assertRaisesRegex(RuntimeError,"OWNED_FETCH_STOP"):
                runtime.hydrate_isolated_metadata_target(clone)
        self.assertEqual(len(captured),2)
        first,second=captured
        self.assertEqual(first[0],"isolated-baseline-hydrate")
        self.assertEqual(second[0],"isolated-metadata-hydrate")
        self.assertIn("--no-filter",first[1])
        self.assertIn("--filter=blob:limit=131072",second[1])
        for _,args,options in captured:
            self.assertIn("--refetch",args)
            self.assertIn("--no-write-fetch-head",args)
            self.assertEqual(options["seconds"],1200)
            self.assertTrue(options["network"])
        self.assertIs(C.Runtime.git,original)

    def test29_full_fifteen_commit_domain_uses_sixty_three_phases(self):
        result=required_hydration_fixture(self,maximum=True)
        self.assertEqual(len(result["roles"]),15)
        self.assertEqual(len(result["calls"]),63)
        self.assertEqual(sum(name.startswith("fetch-") for _,name,_,_ in result["calls"]),15)
        self.assertEqual(C.LIMITS["required_commits"],15)
        self.assertEqual(C.LIMITS["phase_seconds"],1200)
        with tempfile.TemporaryDirectory() as temp:
            env=C.clean_environment(Path(temp),Path(temp))
            self.assertEqual(env["GIT_NO_LAZY_FETCH"],"1")
    def test30_actual_restore_data_refetches_full_custody_before_reads(self):
        for wrong_ref in (False,True):
            with self.subTest(wrong_ref=wrong_ref),tempfile.TemporaryDirectory() as temp:
                control,binding,adoption=input_fixture()
                binding_raw=C.encoded(binding);control["input_binding"]=C.pin(binding_raw)
                data_raw=(C.BUNDLE/"metadata-input"/"Root-current95-DATA.json").read_bytes()
                transport=control["input_transport"];bridge=adoption["metadata_composition"]
                root=Path(temp);runtime=object.__new__(C.Runtime)
                runtime.repo=root/"repo";runtime.repo.mkdir()
                runtime.out=root/"evidence";runtime.out.mkdir()
                runtime.inputs=root/"inputs";runtime.inputs.mkdir()
                runtime.private=root/"private";runtime.private.mkdir()
                runtime.control=control;runtime.save=mock.Mock()
                records={"input-binding.json":binding_raw,"Root-input-DATA.json":data_raw,
                         "ownership.json":b"owned synthetic fixture only\n"}
                def blob(name,expected):
                    raw=records[name]
                    if name!="ownership.json":self.assertEqual(C.pin(raw),expected)
                    (runtime.inputs/name).write_bytes(raw)
                runtime.blob=blob;calls=[]
                def git(name,args,**options):
                    calls.append((name,list(args),dict(options)))
                    if name=="input-custody-advertised":
                        self.assertEqual(args,["ls-remote","--heads",
                            "https://github.com/"+C.SPEC["repository"]+".git",transport["ref"]])
                        value=("0"*40 if wrong_ref else transport["commit"])+"\t"+transport["ref"]+"\n"
                        return {},value.encode("ascii")
                    self.assertEqual(name,"input-custody-fetch")
                    self.assertEqual(args,["fetch","--no-tags","--no-recurse-submodules","--depth=1",
                        "--refetch","--no-filter","https://github.com/"+C.SPEC["repository"]+".git",transport["commit"]])
                    self.assertEqual(options,{"network":True,"seconds":1200})
                    return {},b""
                runtime.git=git
                def proc(name,args,**options):
                    self.assertEqual([x[0] for x in calls],["input-custody-advertised","input-custody-fetch"])
                    self.assertEqual(name,"restore-typed-metadata-input")
                    self.assertEqual(options,{"seconds":900,"memory":4294967296,"output_cap":201326592})
                    self.assertIn(str(C.BUNDLE/"restore_metadata_custody.py"),args)
                    self.assertIn(C.SPEC["bundle_files"]["append_metadata_input.py"]["sha256"],args)
                    self.assertNotIn("compose_metadata_owners.py",args)
                    folder=runtime.out/"original-input"/"export";folder.mkdir(parents=True)
                    receipt={"schema":"p196.metadata-input.gzip-Git-restoration.v1",
                        "status":"RESTORED_EXACT_CURRENT95_METADATA",
                        "reader":C.SPEC["bundle_files"]["restore_metadata_custody.py"],"profile":C.SPEC["profile"],
                        "binding":control["input_binding"],"Root_DATA_adoption":control["input_DATA_adoption"],
                        "custody":bridge["git_custody"]["custody"],"candidate":bridge["git_custody"]["candidate"],
                        "catalog":transport["catalog"],"typed_tree":transport["tree"],
                        "selected_gzip_members":{n:{"owned_fixture_only":True} for n in bridge["git_custody"]["selected_files"]},
                        "original_requests":0,"native_commands":0,"repository_mutated":False,
                        "git_objects_created":False,"refs_changed":False}
                    (folder/"transport.json").write_bytes(C.encoded(receipt))
                    return {"status":"PASS","owned_fixture_only":True},b""
                runtime.proc=mock.Mock(side_effect=proc)
                real_pin=C.file_pin
                def measured(path,cap):
                    if Path(path).parent==runtime.out/"original-input"/"export" and Path(path).name in binding["source_input_files"]:
                        return binding["source_input_files"][Path(path).name]
                    return real_pin(path,cap)
                with mock.patch.object(C,"file_pin",side_effect=measured),mock.patch.dict(C.STATE,{},clear=True):
                    if wrong_ref:
                        with self.assertRaisesRegex(C.G.Refusal,"EXACT_INPUT_CUSTODY_REF"):runtime.restore_data()
                        runtime.proc.assert_not_called()
                        self.assertEqual(len(calls),1)
                    else:
                        self.assertEqual(runtime.restore_data(),binding)
                        self.assertFalse(C.STATE["input_custody"]["registration_rerun"])
                        self.assertEqual(C.STATE["input_custody"]["original_requests"],0)
                        runtime.proc.assert_called_once()
                        self.assertEqual(len(calls),2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
