"""Data-only custody of accepted split Head/Forward objects; original213 context is mandatory."""
from pathlib import Path
import hashlib
import re
import restore_imports as original

SCHEMA = "p196-r64-k3-two-accepted-inputs-v1"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
SCALAR_MODULE = "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"
SCALAR_OBJECT_SHA = "8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5"
EXACT_TARGETS = (
    ("P196.Direct196Nongrowth.K3NotNineHeadRefinement",
     "7a75798999b7b6220863a395a169a5f236a25f508625fbc66bc18f1b33db9094",
     "c841b022be57f14ab38c72567d3f568489707b796788197407a228f9b445334d"),
    ("P196.Direct196Nongrowth.K3NotNineForwardRefinement",
     "184cc9cac84c6946d7d8b9fafe3881e84f8e8835ab0dcebdcd4a766808e52562",
     "b8f15e1202f9e09c7afa7d3ba1aa52c05f05d29219563a15e23d66594ea55fd8"),
)
NAMES = tuple(row[0] for row in EXACT_TARGETS)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]


def need(ok, message):
    original.need(ok, "prior-k3-two: " + message)


def read(path):
    return original.parse_json(Path(path).read_bytes())


def pinned(packet, pins, name):
    return original.parse_json(original.pinned_file(packet, name, pins))


def validate_manifest(packet, pins):
    spec = pins["prior_k3_imports"]
    need(spec["file"] == "PRIOR_K3_INPUTS.json"
         and spec["sha256"] == pins["files"][spec["file"]], "input descriptor pin")
    manifest = pinned(packet, pins, spec["file"])
    need(manifest.get("schema") == SCHEMA and manifest.get("toolchain") == TOOLCHAIN
         and manifest.get("enabled") is True
         and manifest.get("status") == "ACTUAL_ORIGINAL_TWO_ACCEPTANCE_BOUND",
         "original two-module acceptance/custody is still pending")
    need(manifest.get("expected_import_count") == 2
         and manifest.get("expected_prior_import_count") == 213
         and manifest.get("expected_combined_import_count") == 215
         and manifest.get("new_native_commands_permitted") == 0,
         "cohort/count/native scope")
    need(manifest.get("original207_manifest_sha256") == pins["closure"]["sha256"]
         and manifest.get("additional5_manifest_sha256") == pins["additional_imports"]["sha256"]
         and manifest.get("scalar_manifest_sha256") == pins["scalar_import"]["sha256"],
         "old authority descriptor changed")
    rows = manifest.get("imports")
    need(isinstance(rows, list) and len(rows) == 2
         and tuple((r["module"], r["source"]["sha256"], r["audit"]["sha256"]) for r in rows)
             == EXACT_TARGETS, "exact original source/audit cohort")
    for row in rows:
        need(row.get("trace") is None and row.get("replay_key") is None,
             "standalone acceptance must not invent a trace/ledger key")
    authority = manifest.get("authority", {})
    upstream_bootstrap = pins["prior_k3_imports"].get("upstream_bootstrap")
    need(isinstance(upstream_bootstrap, str)
         and re.fullmatch(r"[0-9a-f]{40}", upstream_bootstrap) is not None,
         "genuine Head/Forward bootstrap remains unresolved")
    need(authority.get("bootstrap") == upstream_bootstrap
         and type(authority.get("run_id")) is int and authority["run_id"] > 0
         and type(authority.get("job_id")) is int and authority["job_id"] > 0
         and authority.get("run_attempt") == 1, "original run/job authority")
    provider = manifest["providers"]["k3_two_actual"]
    need(provider.get("kind") == "artifact" and provider.get("source_commit") == upstream_bootstrap
         and provider.get("run_id") == authority["run_id"]
         and provider.get("artifact_id") == authority["artifact_id"]
         and provider.get("sha256") == authority["artifact_sha256"]
         and provider.get("bytes") == authority["artifact_bytes"], "original artifact authority binding")
    return manifest


def check_original_acceptance(packet, pins, manifest, paths, baseline, original_snapshot, additional, scalar):
    old = pinned(packet, pins, "prior_two/gate_pins.json")
    upstream_bootstrap = manifest["authority"]["bootstrap"]
    need(old.get("enabled") is True and old.get("activation_blockers") == [],
         "actual upstream gate readiness remains unresolved")
    need(tuple((r["module"], r["source_sha256"], r["audit_sha256"])
               for r in old["targets"]) == EXACT_TARGETS,
         "original frozen two-target pins")
    need(old["runtime"] == pins["runtime"] and old["limits"] == pins["limits"],
         "original runtime/resource identity")
    need(old["new_scope"] == {"accepted_inputs": 213, "new_modules": 2,
                             "new_endpoints": 2, "native_stages": 6},
         "original native scope")
    run, export = read(paths["run"]), read(paths["export"])
    need(original.digest(paths["gate_pins"]) == original.digest(packet/"prior_two/gate_pins.json"),
         "actual original gate-pins bytes")
    need(original.digest(paths["controller"]) == pins["files"]["prior_two/run_gate.py"],
         "actual original controller bytes")
    need(run.get("status") == "passed" and "failure" not in run
         and run.get("source_commit") == upstream_bootstrap
         and run.get("pins_sha256") == original.digest(paths["gate_pins"])
         and run.get("runtime") == old["runtime"],
         "actual original status/source/runtime")
    need(run.get("native_processes_started") == run.get("native_launch_attempts") == 6
         and run.get("version_probes") == 0, "actual original command cardinality")
    need(run.get("accepted_import_count") == 213 and run.get("original207_import_count") == 207
         and run.get("additional_import_count") == 5
         and run.get("accepted_import_snapshot") == original_snapshot
         and run.get("additional_import_snapshot") == additional["snapshot"]
         and run.get("additional_original_acceptance") == additional["acceptance"]
         and run.get("scalar_import_count") == 1
         and run.get("scalar_import_snapshot") == scalar["snapshot"]
         and run.get("scalar_original_acceptance") == scalar["acceptance"],
         "original207/additional5/Scalar object authorities differ")
    need(len(baseline) == len(original_snapshot) == 207
         and len(additional["snapshot"]) == 5, "restored prior context")
    combined = dict(original_snapshot)
    need(not set(combined) & set(additional["snapshot"]), "old physical object overlap")
    combined.update(additional["snapshot"])
    scalar_relative = original.module_path(SCALAR_MODULE, ".olean")
    need(scalar["snapshot"] == {scalar_relative: SCALAR_OBJECT_SHA}
         and not set(combined) & set(scalar["snapshot"]),
         "Scalar physical identity or original context overlap")
    combined.update(scalar["snapshot"])
    need(len(combined) == 213, "complete original213 object context")
    local_scalar = read(Path(scalar["evidence"])/"intake.json")
    old_scalar = read(paths["scalar_intake"])
    need(local_scalar.get("status") == old_scalar.get("status") == "passed"
         and local_scalar.get("native_commands_run") == old_scalar.get("native_commands_run") == 0
         and local_scalar.get("snapshot") == old_scalar.get("snapshot") == scalar["snapshot"]
         and local_scalar.get("acceptance") == old_scalar.get("acceptance") == scalar["acceptance"]
         and run.get("scalar_intake_sha256") == original.digest(paths["scalar_intake"]),
         "actual upstream Scalar authority differs from restored genuine authority")
    def scalar_identity(receipt):
        modules = receipt.get("modules")
        need(isinstance(modules, list) and len(modules) == 1
             and modules[0].get("module") == SCALAR_MODULE,
             "upstream Scalar source cohort")
        row = modules[0]
        return {k: row.get(k) for k in ("module", "imports", "source_sha256", "source_bytes",
                "object_sha256", "object_bytes", "original_acceptance_kind",
                "original_trace", "original_replay_key")}
    need(scalar_identity(local_scalar) == scalar_identity(old_scalar),
         "upstream Scalar source/object/null-key identity changed")
    links = run.get("accepted_import_links", {})
    need(set(links) == set(combined)
         and all(links[p].get("object_sha256") == value for p, value in combined.items()),
         "original accepted links/object identities")
    review_spec = manifest["independent_actual_review"]
    review = pinned(packet, pins, review_spec["file"])
    need(original.digest(packet/review_spec["file"]) == review_spec["sha256"]
         and isinstance(review_spec.get("status"), str) and review_spec["status"].startswith("PASS")
         and review.get("status") == review_spec["status"],
         "actual independent review not pinned")
    need(export.get("job_status") == "success"
         and export.get("old_import_roots_exported") is False
         and export.get("provider_cache_exported") is False
         and export.get("runtime_binary_archive_exported") is False,
         "actual original export scope")
    allowed = {"r64-k3-split-head-forward/objects/"+original.module_path(n, ".olean") for n in NAMES}
    need(set(export.get("allowed_new_objects", [])) == allowed, "actual exported object cohort")
    for key, spec in manifest["evidence"].items():
        if key != "export":
            need(export["members"].get(spec["member"]) ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "original evidence member binding: "+key)
    for row in manifest["imports"]:
        for role in ("source", "object", "audit"):
            spec = row[role]
            need(export["members"].get(spec["member"]) ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "original selected product binding")
    targets, stages = run.get("targets"), run.get("stages")
    need(isinstance(targets, list) and len(targets) == 2
         and [t.get("module") for t in targets] == list(NAMES)
         and isinstance(stages, list) and len(stages) == 6, "actual completed target/stage set")
    compiler = run["runtime"]["compiler_sha256"]
    need(compiler == pins["runtime"]["compiler_sha256"], "compiler identity")
    graph = {n:[d for d in r["imports"] if d.startswith(("P196.", "P196Research13."))]
             for n,r in baseline.items()}
    additional_receipt = read(Path(additional["evidence"])/"intake.json")
    graph.update({r["module"]:[d for d in r["imports"] if d.startswith(("P196.", "P196Research13."))]
                  for r in additional_receipt["modules"]})
    graph[SCALAR_MODULE] = [d for d in local_scalar["modules"][0]["imports"]
                            if d.startswith(("P196.", "P196Research13."))]
    objects = {}
    for index, (target, spec, imported) in enumerate(zip(targets, old["targets"], manifest["imports"])):
        name = imported["module"]
        need(target.get("status") == "passed" and target.get("module") == name
             and target.get("source_sha256") == spec["source_sha256"] == imported["source"]["sha256"]
             and target.get("audit_sha256") == spec["audit_sha256"] == imported["audit"]["sha256"]
             and target.get("object_sha256") == imported["object"]["sha256"]
             and set(target.get("endpoint_axioms", {})) == set(spec["endpoints"]),
             "actual original target/type/axiom identity")
        need(all(isinstance(a,list) and set(a) <= ALLOWED for a in target["endpoint_axioms"].values()),
             "actual original forbidden axioms")
        graph[name] = imported["imports"]
        relative = original.module_path(name, ".olean")
        objects[relative] = imported["object"]["sha256"]
        for offset, role in enumerate(("compile", "official_replay", "imported_audit")):
            stage = stages[3*index+offset]
            need(stage.get("module") == name and stage.get("stage") == role
                 and stage.get("status") == "passed" and type(stage.get("returncode")) is int
                 and stage["returncode"] == 0 and stage.get("timeout", False) is False
                 and "launch_error" not in stage, "actual original native stage failed")
            log = paths["log_"+name.rsplit(".",1)[-1]+"_"+role]
            need(original.digest(log) == stage["log_sha256"], "actual original stage log")
            cwd = Path(stage["cwd"])
            object_root = cwd.parent/"objects"
            need(run["project_lean_roots"][0] == str(object_root), "actual original object-root identity")
            command = stage.get("command")
            if role == "official_replay":
                need(isinstance(command,list) and len(command)==2 and command[1]==name
                     and command[0].endswith("/runtime/checker/.lake/build/bin/lean4checker"),
                     "actual same-object checker command")
            else:
                need(isinstance(command,list) and command[1:6]==FLAGS
                     and command[0].endswith("/runtime/toolchain/bin/lean"),
                     "actual strict compiler flags")
                expected = (["-o",str(object_root/relative),original.module_path(name,".lean")]
                            if role=="compile" else ["Audits/"+name.rsplit(".",1)[-1]+".lean"])
                need(command[6:]==expected, "actual compile/full-type audit command")
            state = stage.get("postcheck", {})
            need(state.get("status") == "passed" and state.get("failures") == []
                 and state.get("accepted_import_count") == state.get("actual_link_count") == 213
                 and state.get("new_object_hashes") == objects
                 and state.get("runtime", {}).get("status") == "passed",
                 "actual original stage object/runtime postcheck")
            if role == "imported_audit":
                text = Path(log).read_text()
                for endpoint in spec["endpoints"]:
                    aliases={endpoint,spec["audit_print_names"][endpoint]}
                    pattern=r"(?:"+"|".join(re.escape("'"+a+"'") for a in aliases)+r") (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
                    hits=list(re.finditer(pattern,text))
                    need(len(hits)==1, "actual original full-type/axiom report")
                    axioms=[a.strip() for a in (hits[0].group(1) or "").split(",") if a.strip()]
                    need(axioms==target["endpoint_axioms"][endpoint], "actual original axiom list")
    need(run.get("source_graph")==graph and len(graph)==215, "actual original complete source graph")
    state=run.get("latest_postcheck", {})
    need(state.get("status")=="passed" and state.get("failures")==[]
         and state.get("accepted_import_count")==state.get("actual_link_count")==213
         and state.get("new_object_hashes")==objects
         and state.get("runtime",{}).get("status")=="passed",
         "actual original final object/runtime postcheck")
    return {"status":"ORIGINAL_TWO_K3_ACCEPTANCE_BOUND","source_commit":upstream_bootstrap,
            "run_id":manifest["authority"]["run_id"],"job_id":manifest["authority"]["job_id"],
            "receipt_sha256":original.digest(paths["run"]),
            "export_sha256":original.digest(paths["export"]),
            "review_sha256":review_spec["sha256"],"original_native_stages":6,
            "original_endpoints":2,"old_native_commands":0,"new_ledger_entries":0,
            "trace_keys_created":False,"ledger_installed_or_merged":False}


def restore_prior_k3(packet,pins,cache_root,import_root,evidence_root,original_evidence,original_snapshot,additional,scalar):
    packet,cache_root,import_root,evidence_root=map(original.clean_root,(packet,cache_root,import_root,evidence_root))
    need(not import_root.exists(),"new physical accepted-two root must be absent")
    for other in (packet,cache_root,evidence_root,original_evidence,Path(additional["root"]),
                  Path(scalar["root"]),Path(scalar["evidence"])):
        need(import_root!=other and import_root not in other.parents and other not in import_root.parents,
             "accepted-two root overlaps another authority")
    manifest=validate_manifest(packet,pins)
    baseline_receipt=read(original_evidence/"intake.json")
    need(baseline_receipt.get("status")=="passed","original207 intake failed")
    baseline={r["module"]:r for r in baseline_receipt["modules"]}
    original.mkdir(import_root);original.mkdir(evidence_root)
    original.preserve_bytes(evidence_root/"PRIOR_K3_INPUTS.json",original.pinned_file(packet,"PRIOR_K3_INPUTS.json",pins))
    intake={"schema":SCHEMA,"status":"restoring","native_commands_run":0,"modules":[],"records":{},"downloads":[]}
    resolver=None
    try:
        resolver=original.Resolver(manifest,cache_root)
        paths,frozen={},{}
        for key,spec in manifest["evidence"].items():
            p=resolver.materialize(spec)
            saved=evidence_root/"original-evidence"/(key+".bin")
            original.copy_exact(p,saved,spec["sha256"],spec["bytes"])
            paths[key]=saved;frozen[str(saved)]=spec["sha256"]
            intake["records"][key]={"path":str(saved),"provider":spec}
        acceptance=check_original_acceptance(packet,pins,manifest,paths,baseline,original_snapshot,additional,scalar)
        snapshot={}
        for row in manifest["imports"]:
            name=row["module"]
            need(name not in baseline,"accepted two overlaps original207")
            source=resolver.materialize(row["source"]);obj=resolver.materialize(row["object"])
            audit=resolver.materialize(row["audit"])
            need(original.lean_imports(source.read_bytes())==row["imports"],"accepted source imports")
            source_path=evidence_root/original.module_path(name,".lean")
            object_path=import_root/original.module_path(name,".olean")
            audit_path=evidence_root/"original-audits"/(name.rsplit(".",1)[-1]+".lean")
            for a,b,spec in [(source,source_path,row["source"]),(obj,object_path,row["object"]),(audit,audit_path,row["audit"])]:
                original.copy_exact(a,b,spec["sha256"],spec["bytes"])
            frozen[str(source_path)]=row["source"]["sha256"]
            frozen[str(audit_path)]=row["audit"]["sha256"]
            snapshot[original.module_path(name,".olean")]=row["object"]["sha256"]
            intake["modules"].append({"module":name,"imports":row["imports"],"source_path":str(source_path),
                "source_sha256":row["source"]["sha256"],"object_path":str(object_path),
                "object_sha256":row["object"]["sha256"],"trace":None,"replay_key":None})
        original.freeze_imports(import_root);original.verify_unchanged(import_root,snapshot)
        intake.update(status="passed",snapshot=snapshot,acceptance=acceptance,downloads=resolver.downloads,frozen_files=frozen)
        original.write_json(evidence_root/"intake.json",intake)
        return {"root":str(import_root),"evidence":str(evidence_root),"snapshot":snapshot,"acceptance":acceptance}
    except Exception as error:
        intake.update(status="failed",error_type=type(error).__name__,error=str(error))
        if resolver is not None:intake["downloads"]=resolver.downloads
        original.write_json(evidence_root/"intake.json",intake)
        raise
    finally:
        if resolver is not None:resolver.close()


def bind_prior_k3(prior,baseline_names,existing_plan,frozen):
    root,evidence=Path(prior["root"]),Path(prior["evidence"])
    receipt=read(evidence/"intake.json")
    need(receipt.get("status")=="passed" and receipt.get("native_commands_run")==0
         and tuple(r["module"] for r in receipt["modules"])==NAMES
         and receipt["snapshot"]==prior["snapshot"] and receipt["acceptance"]==prior["acceptance"],
         "accepted-two restoration did not pass")
    need(not set(NAMES)&set(baseline_names),"accepted-two source authority overlaps")
    original.verify_unchanged(root,prior["snapshot"])
    frozen[str(evidence/"intake.json")]=original.digest(evidence/"intake.json")
    frozen.update(receipt["frozen_files"])
    plan,graph={},{}
    for row in receipt["modules"]:
        name=row["module"];relative=original.module_path(name,".olean")
        source=evidence/original.module_path(name,".lean");obj=root/relative
        need(relative not in existing_plan and row["source_path"]==str(source)
             and row["object_path"]==str(obj) and original.digest(source)==row["source_sha256"]
             and original.digest(obj)==row["object_sha256"]==prior["snapshot"][relative],
             "accepted-two source/object binding changed")
        deps=original.lean_imports(source.read_bytes())
        need(deps==row["imports"],"accepted-two actual source graph")
        graph[name]=[d for d in deps if d.startswith(("P196.","P196Research13."))]
        plan[relative]={"target":str(obj),"object_sha256":row["object_sha256"]}
    return plan,graph
