#!/usr/bin/env python3
"""Authenticate an actual official export and restore only required old imports.
This module never builds, replays, synthesizes a trace, or edits a replay ledger.
"""
import hashlib,json,os,shutil,stat
from pathlib import Path

def need(condition,message):
    if not condition: raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def file_sha(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""): h.update(block)
    return h.hexdigest()

def member(root,relative):
    p=Path(relative)
    need(not p.is_absolute() and relative and ".." not in p.parts,"Unsafe member: "+relative)
    path=root/p
    for parent in (path,*path.parents):
        if parent==root.parent: break
        need(not parent.is_symlink(),"Symlink member: "+relative)
    need(path.is_file() and path.resolve().is_relative_to(root.resolve()),"Missing regular member: "+relative)
    return path

def checked(root,pin):
    path=member(root,pin["path"])
    need(path.stat().st_size==pin["bytes"] and file_sha(path)==pin["sha256"],"Hash/size mismatch: "+pin["path"])
    return path

def write_json(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:
        f.write(raw);f.flush();os.fsync(f.fileno())

def replay_key(root,module,toolchain):
    base=root/"lean/.lake/build/lib/lean"/module.replace(".","/")
    h=hashlib.sha256(toolchain.encode())
    for path in (Path(str(base)+".olean"),Path(str(base)+".trace")):
        if path.suffix==".trace" and not path.exists(): continue
        with path.open("rb") as f:
            for block in iter(lambda:f.read(1<<20),b""): h.update(block)
    return h.hexdigest()

def merged_registry(repo,excluded):
    reg=json.loads(member(repo,"lean/registry.json").read_bytes())
    for path in sorted((repo/"lean/registry.d").glob("*.json")):
        relative=path.relative_to(repo).as_posix()
        if relative in excluded: continue
        value=json.loads(member(repo,relative).read_bytes())
        need(list(value)==[path.stem] and path.stem not in reg["projects"],"Registry collision: "+relative)
        reg["projects"].update(value)
    return reg

def check_inherited_prerequisites(profile,manifest,report,own,accepted,modules,ledger,
                                  files,restored,comparison):
    """Metadata-only guard, called only after restore authenticates all input bytes."""
    inherited=profile["required_prior_inherited_accepted_modules"]
    selected=profile.get("required_prior_selected_modules",{})
    need(profile.get("inherited_prerequisite_contract")==
         "p196-authenticated-inherited-import-v1","Unknown inherited prerequisite contract.")
    need(isinstance(inherited,dict) and inherited and isinstance(selected,dict) and selected,
         "Inherited requirements need explicit nonempty inherited and selected inventories.")
    for module,pin in list(inherited.items())+list(selected.items()):
        need(isinstance(module,str) and isinstance(pin,str) and len(pin)==64 and
             all(c in "0123456789abcdef" for c in pin),"Invalid prerequisite source pin.")
    need(not (set(inherited)&(set(selected)|set(profile["source_modules"]))),
         "Inherited requirements overlap selected or new modules.")
    need(manifest["schema_version"]==2 and
         manifest["receipt_kind"]=="incremental_official_only",
         "Inherited requirements need a genuine schema2 incremental export.")
    need(set(own)==set(accepted)==set(selected) and
         all(own[m]==pin for m,pin in selected.items()),
         "Immediate upstream selection is not the required exact pilot inventory.")
    need(restored["status"]=="EXACT_AUTHENTIC_OLD_IMPORTS_RESTORED" and
         all(restored[k] is False for k in
             ("new_build","new_replay","original_export_modified","ledger_entries_created_or_modified")),
         "Original import restoration did not preserve unchanged accepted evidence.")
    parent=manifest["parent_import_manifest_sha256"]
    need(isinstance(parent,str) and len(parent)==64 and
         all(c in "0123456789abcdef" for c in parent) and
         restored["original_manifest_sha256"]==parent,
         "Inherited parent manifest binding mismatch.")
    preserved=restored["preserved_modules"]
    need(len(preserved)==len(set(preserved)) and
         set(preserved)==set(restored["keys"])==set(restored["module_replay_scopes"]) and
         len(manifest["original_import_modules_preserved"])==len(preserved) and
         set(manifest["original_import_modules_preserved"])==set(preserved),
         "Inherited preserved-module inventory mismatch.")
    need(comparison["status"]=="OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED" and
         comparison["after_official_verification"] is True and
         comparison["old_import_modules"]==len(preserved) and
         comparison["old_ledger_entries"]==len(restored["ledger"]),
         "Original post-verification import comparison did not pass.")
    additions=set(ledger)-set(restored["ledger"])
    need(all(ledger.get(m)==key for m,key in restored["ledger"].items()) and
         additions==set(selected)==set(comparison["new_ledger_modules"]) and
         len(comparison["new_ledger_modules"])==len(additions),
         "Original ledger was changed or gained modules outside the selected pilot.")
    old_files={row["path"]:row for row in restored["files"]}
    need(len(old_files)==len(restored["files"]),"Duplicate original restored file records.")
    evidence={}
    for module,pin in sorted(inherited.items()):
        need(module in preserved and module in modules and
             module not in own and module not in accepted,
             "Required inherited module was not preserved outside the selected report: "+module)
        row=modules[module]
        need(row["source_sha256"]==report["source_modules_sha256"].get(module)==pin,
             "Required inherited source pin mismatch: "+module)
        key=row["official_replay_key"]
        need(isinstance(key,str) and len(key)==64 and all(c in "0123456789abcdef" for c in key) and
             ledger.get(module)==restored["ledger"].get(module)==restored["keys"].get(module)==key,
             "Required inherited module lacks its original matching replay key: "+module)
        need(row["replay_scope"]=="EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT" and
             restored["module_replay_scopes"][module] in
             ("EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH",
              "EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT"),
             "Import-only evidence cannot satisfy an inherited accepted prerequisite: "+module)
        for relative in [row["olean"],*row["associated_files"]]:
            need(relative in old_files and relative in files and
                 all(old_files[relative][k]==files[relative][k] for k in ("sha256","bytes","mode")),
                 "Inherited object or associated artifact changed since original restoration: "+relative)
        evidence[module]={"source_sha256":pin,"official_replay_key":key,
            "replay_scope":row["replay_scope"],
            "original_restore_scope":restored["module_replay_scopes"][module],
            "parent_import_manifest_sha256":parent}
    return {"contract":profile["inherited_prerequisite_contract"],
            "immediately_selected_modules":dict(selected),
            "inherited_accepted_modules":evidence,
            "actual_original_import_and_postcompare_receipts_required":True}

def restore(repo,export,upstream,profile,policy,source_imports,receipt_dir):
    need(upstream["ready"] is True,"No authenticated accepted export has been activated.")
    manifest_path=checked(export,upstream["manifest"])
    need(manifest_path.parent==export and manifest_path.name=="FILE_MANIFEST.json","Export root mismatch.")
    manifest=json.loads(manifest_path.read_bytes())
    need(manifest["schema_version"] in (1,2),"Unsupported accepted export schema.")
    need(manifest["status"]=="ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED","Export is not accepted.")
    need(manifest["official_ledger_copied_unchanged"] is True and
         manifest["ledger_entries_created_or_modified"] is False,"Ledger provenance mismatch.")
    for flag in ("new_build","new_kernel_replay","new_axiom_audit","new_native_query"):
        need(manifest[flag] is False,"Exporter performed unapproved work: "+flag)
    need(manifest["helper_sha256"]==upstream["export_helper_sha256"],"Wrong export helper.")
    files={row["path"]:row for row in manifest["files"]}
    need(len(files)==len(manifest["files"])==manifest["file_count"],"Duplicate export paths.")
    need(sum(row["bytes"] for row in files.values())==manifest["total_bytes"],"Export byte total mismatch.")
    observed=set()
    for path in export.rglob("*"):
        need(not path.is_symlink(),"Symlink in export.")
        if path.is_file(): observed.add(path.relative_to(export).as_posix())
    need(observed==set(files)|{"FILE_MANIFEST.json"},"Missing or unexpected export files.")
    for relative,row in files.items():
        checked(export,row)
        need(type(row["mode"]) is int and 0<=row["mode"]<=0o777,"Invalid preserved mode: "+relative)

    acceptance=json.loads(checked(export,upstream["acceptance"]).read_bytes())
    report=json.loads(checked(export,upstream["verification"]).read_bytes())
    source=json.loads(checked(export,upstream["source_receipt"]).read_bytes())
    finish=json.loads(checked(export,upstream["build_or_verification_exit"]).read_bytes())
    for pin in (upstream["acceptance"],upstream["verification"],upstream["source_receipt"],
                upstream["build_or_verification_exit"]):
        need(files[pin["path"]]["sha256"]==pin["sha256"] and files[pin["path"]]["bytes"]==pin["bytes"],
             "Receipt is not in accepted export.")
    need(acceptance["status"]=="ACTUAL_FIXED_SOURCE_CANONICAL_PASS_PUBLICATION_PENDING",
         "No actual canonical acceptance.")
    need(manifest["source_commit"]==acceptance["commit"]==report["source_commit"]==
         source["commit"]==finish["source_commit"]==upstream["source_commit"],"Accepted commit mismatch.")
    need(manifest["source_tree"]==acceptance["tree"]==source["tree"]==upstream["source_tree"],
         "Accepted tree mismatch.")
    need(manifest["bootstrap"]==acceptance["bootstrap"]==source["bootstrap"]==upstream["bootstrap"],
         "Bootstrap mismatch.")
    need(report["status"]=="passed" and report["errors"]==[] and report["mode"]=="changed",
         "Official report did not pass the changed-only gate.")
    need(report["base"]==acceptance["base"]==manifest["base"],"Accepted baseline mismatch.")
    need(manifest["acceptance_receipt_sha256"]==upstream["acceptance"]["sha256"],
         "Acceptance binding mismatch.")
    need(manifest["verification_report_sha256"]==acceptance["verification_report_sha256"]==
         upstream["verification"]["sha256"],"Report binding mismatch.")
    need(acceptance["verification_report_bytes"]==upstream["verification"]["bytes"],"Report size mismatch.")
    need(finish["exit_code"]==0,"Original official process did not succeed.")
    if manifest["schema_version"]==1:
        need(upstream["build_or_verification_exit"]["path"]=="receipts/full_build_receipt.json",
             "Original schema requires its real original build receipt.")
    else:
        need(manifest["receipt_kind"]=="incremental_official_only" and
             upstream["build_or_verification_exit"]["path"]=="receipts/verification_exit.json" and
             finish["operation"]=="official_verify" and finish["timed_out"] is False,
             "Incremental official receipt mismatch.")
    for phase in ("rules","build","kernel_replay","axioms"):
        need(report["phases"][phase]["status"]=="passed","Unaccepted official phase: "+phase)
    need(report["phases"]["kernel_replay"]["incomplete_count"]==0,"Incomplete replay.")
    need(set(report["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"},
         "Axiom policy mismatch.")
    own=acceptance["own_source_modules"]
    accepted=report["phases"]["kernel_replay"]["accepted_module_keys"]
    need(set(manifest["own_modules"])==set(own) and set(own)<=set(accepted),"Own acceptance is incomplete.")
    need(all(report["source_modules_sha256"][m]==v for m,v in own.items()),"Accepted source mismatch.")
    for module,pin in profile.get("required_prior_selected_modules",{}).items():
        need(own.get(module)==pin and module in accepted,
             "Required shared module lacks genuine prior selected acceptance: "+module)
    material={"modules":report["source_modules_sha256"],"registry":report["registry_sha256"],
              "toolchain":report["toolchain"]}
    need(sha(json.dumps(material,sort_keys=True).encode())==report["source_tree_sha256"]==
         manifest["verification_source_tree_sha256"]==acceptance["source_tree_sha256"],
         "Original source fingerprint mismatch.")
    need(report["verification_script_sha256"]==policy["tools/verify.py"]["sha256"] and
         report["verification_support_sha256"]["lean_source.py"]==policy["tools/lean_source.py"]["sha256"],
         "Verifier identity mismatch.")
    for relative in ("tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml"):
        expected=policy[relative]
        need(files[relative]["sha256"]==expected["sha256"] and files[relative]["bytes"]==expected["bytes"],
             "Exported tool input mismatch: "+relative)
        checked(repo,dict(expected,path=relative))
    toolchain=member(repo,"lean/lean-toolchain").read_text().strip()
    need(toolchain==manifest["toolchain"]==report["toolchain"]=="leanprover/lean4:v4.19.0",
         "Toolchain mismatch.")

    new=set(profile["source_modules"])
    for module in new:
        for directory in ("lean/.lake/build/lib/lean","lean/.lake/build/ir"):
            stem=repo/directory/module.replace(".","/")
            need(not list(stem.parent.glob(stem.name+".*")),
                 "An unactivated new-module cache already exists: "+module)
    current={p.relative_to(repo/"lean").as_posix()[:-5].replace("/","."):file_sha(p)
             for p in (repo/"lean/P196").rglob("*.lean")}
    need(new<=set(current) and {m:v for m,v in current.items() if m not in new}==
         report["source_modules_sha256"],"Current old source is not source-equivalent to accepted source.")
    for module in set(current)-new:
        text=member(repo,"lean/"+module.replace(".","/")+".lean").read_text()
        need(not (set(source_imports(text))&new),
             "An old module imports a new module and would require rebuilding: "+module)
    old_registry=merged_registry(repo,set(profile["registry_paths"]))
    need(sha(json.dumps(old_registry,sort_keys=True).encode())==report["registry_sha256"],
         "Current old registry is not source-equivalent to accepted registry.")
    lock_relative="lean/lake-manifest.json"
    lock_present=(repo/lock_relative).exists()
    if lock_relative in files and lock_present:
        checked(repo,files[lock_relative])
    if lock_relative not in files:
        need(not lock_present,"Current Lake lock differs from the genuine accepted export.")

    ledger_path=member(export,"lean/.lake/kernel-replay-ok.json")
    ledger=json.loads(ledger_path.read_bytes())
    need(isinstance(ledger,dict) and not (new&set(ledger)),"New module unexpectedly appears in old ledger.")
    modules={row["module"]:row for row in manifest["P196_import_closure"]}
    need(len(modules)==len(manifest["P196_import_closure"]),"Duplicate closure modules.")
    for module,row in modules.items():
        need((module=="P196" or module.startswith("P196.")) and
             all(part.isidentifier() for part in module.split(".")),"Unsafe module name.")
        expected_source="lean/"+module.replace(".","/")+".lean"
        expected_olean="lean/.lake/build/lib/lean/"+module.replace(".","/")+".olean"
        need(row["source"]==expected_source and row["olean"]==expected_olean,"Module path mismatch.")
        raw=member(export,expected_source).read_bytes()
        need(sha(raw)==row["source_sha256"]==report["source_modules_sha256"][module] and
             member(repo,expected_source).read_bytes()==raw,"Import source mismatch: "+module)
        need(source_imports(raw.decode())==row["imports"],"Import list mismatch: "+module)
        key=replay_key(export,module,toolchain)
        need(key==row["official_replay_key"],"Original replay key mismatch: "+module)
        scope=row["replay_scope"]
        if scope=="EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH":
            need(accepted.get(module)==ledger.get(module)==key,"Selected replay mismatch: "+module)
        elif scope=="EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT":
            need(module not in accepted and ledger.get(module)==key,"Ledger replay mismatch: "+module)
        else:
            need(scope=="IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM" and
                 module not in accepted and ledger.get(module)!=key,"Import-only scope mismatch: "+module)
    inherited_evidence=None
    if ("required_prior_inherited_accepted_modules" in profile or
            "inherited_prerequisite_contract" in profile):
        receipts={}
        for relative in ("receipts/IMPORT_RESTORE.json","receipts/IMPORT_COMPARE_AFTER.json"):
            need(relative in files,"Missing authenticated inherited-prerequisite receipt: "+relative)
            receipts[relative]=json.loads(checked(export,files[relative]).read_bytes())
        inherited_evidence=check_inherited_prerequisites(
            profile,manifest,report,own,accepted,modules,ledger,files,
            receipts["receipts/IMPORT_RESTORE.json"],receipts["receipts/IMPORT_COMPARE_AFTER.json"])
    required=set();visited=set();pending=list(new)
    while pending:
        module=pending.pop()
        if module in visited: continue
        visited.add(module)
        if module in new:
            deps=source_imports(member(repo,"lean/"+module.replace(".","/")+".lean").read_text())
        else:
            if module in required: continue
            need(module in modules,"Accepted export lacks required import: "+module)
            required.add(module);deps=modules[module]["imports"]
        for dep in deps:
            if dep=="P196" or dep.startswith("P196."): pending.append(dep)
    needed={"lean/.lake/kernel-replay-ok.json"}
    if lock_relative in files and not lock_present: needed.add(lock_relative)
    for module in modules:
        row=modules[module]
        needed.add(row["olean"]);needed.update(row["associated_files"])
    need(all(relative in files for relative in needed),"Unmanifested cache object.")
    total=sum(files[p]["bytes"] for p in needed)
    need(shutil.disk_usage(repo).free>=total+(64<<20),"Insufficient unchanged 64MiB restore headroom.")
    copied=[]
    for relative in sorted(needed):
        need(relative.startswith("lean/.lake/") or relative==lock_relative,
             "Restore attempted a source/tool write.")
        original=member(export,relative);target=repo/relative
        need(not target.exists() and not target.is_symlink(),"Cache destination is not fresh: "+relative)
        for parent in (target.parent,*target.parent.parents):
            if parent==repo.parent: break
            need(not parent.is_symlink(),"Restore destination has a symlink ancestor.")
        target.parent.mkdir(parents=True,exist_ok=True)
        need(target.resolve().is_relative_to(repo.resolve()),"Restore target escaped checkout.")
        before=(original.stat().st_size,file_sha(original),stat.S_IMODE(original.stat().st_mode))
        with original.open("rb") as src,target.open("xb") as dst:
            shutil.copyfileobj(src,dst,1<<20);dst.flush();os.fsync(dst.fileno())
        os.chmod(target,files[relative]["mode"])
        need((original.stat().st_size,file_sha(original),stat.S_IMODE(original.stat().st_mode))==before,
             "Original export changed during copy.")
        need(target.stat().st_size==files[relative]["bytes"] and file_sha(target)==files[relative]["sha256"]
             and stat.S_IMODE(target.stat().st_mode)==files[relative]["mode"],"Restored copy mismatch.")
        copied.append(dict(files[relative],extracted_archive_mode=before[2]))
    if lock_relative in files and lock_present:
        copied.append(dict(files[lock_relative],already_present_byte_identical=True))
    state={"files":copied,"ledger":ledger,"ledger_sha256":file_sha(ledger_path),
           "keys":{m:modules[m]["official_replay_key"] for m in sorted(modules)},
           "toolchain":toolchain,"required_modules":sorted(required),
           "preserved_modules":sorted(modules),
           "original_source_fingerprint":report["source_tree_sha256"],
           "original_manifest_sha256":upstream["manifest"]["sha256"],
           "module_replay_scopes":{m:modules[m]["replay_scope"] for m in sorted(modules)}}
    if inherited_evidence is not None:
        state["inherited_prerequisite_evidence"]=inherited_evidence
    write_json(receipt_dir/"IMPORT_RESTORE.json",dict(state,
        status="EXACT_AUTHENTIC_OLD_IMPORTS_RESTORED",new_build=False,new_replay=False,
        original_export_modified=False,ledger_entries_created_or_modified=False,
        archive_mode_and_manifest_mode_distinguished=True))
    return state

def compare_old(repo,state,new_modules,after_verify=False):
    ledger_rel="lean/.lake/kernel-replay-ok.json"
    for row in state["files"]:
        if row["path"]==ledger_rel and after_verify: continue
        path=checked(repo,row)
        need(stat.S_IMODE(path.stat().st_mode)==row["mode"],"Old cache mode changed: "+row["path"])
    current=json.loads(member(repo,ledger_rel).read_bytes())
    need(all(current.get(m)==key for m,key in state["ledger"].items()),"Old replay ledger entry changed.")
    if after_verify:
        need(set(current)-set(state["ledger"])<=set(new_modules),"Unexpected replay ledger additions.")
    else:
        need(file_sha(member(repo,ledger_rel))==state["ledger_sha256"],"Preflight edited original ledger.")
    for module,key in state["keys"].items():
        need(replay_key(repo,module,state["toolchain"])==key,"Old import replay key changed: "+module)
    return {"status":"OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED",
            "old_import_modules":len(state["keys"]),"old_ledger_entries":len(state["ledger"]),
            "new_ledger_modules":sorted(set(current)-set(state["ledger"])),
            "after_official_verification":after_verify}
