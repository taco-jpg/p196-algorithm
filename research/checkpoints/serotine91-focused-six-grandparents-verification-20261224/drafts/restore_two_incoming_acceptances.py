def restore_two_incoming_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy the two accepted incoming modules with their complete original contexts."""
    pins = spec["incoming_acceptances"]
    expected_modules = [
        "P196.Direct196Nongrowth.FocusedSixIncomingPrefixes",
        "P196.Direct196Nongrowth.NeighborSixGrandparentCuts",
    ]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "Both genuine original incoming-module acceptances are required")
    helper_spec = importlib.util.spec_from_file_location("r91_focused_grandparents_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = 0
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 17,
                "Exactly seventeen previously copied accepted imports are required")
        expected_dependencies = (set(original_dependencies) if selected_index == 0 else {
            "P196.Foundations.LychrelDigitSums",
            "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
            "P196.Agent104P620Witness.PrefixInverse",
            "P196.Agent104P620Witness.PrefixCertificate",
            "P196.Agent104P620Witness.ActualPrefix",
            "P196.Direct196Nongrowth.NeighborFiveRankCertificate",
            "P196.Direct196Nongrowth.NeighborSixImmediateCuts",
            "P196.Direct196Nongrowth.NeighborSixElevenCuts",
        })
        require(len(expected_dependencies) == [17, 8][selected_index]
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies},
                "Complete original incoming-module dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/incoming-acceptance" / name.split(".")[-1]
        provenance.mkdir(parents=True)
        publication = None

        def copy_selected(relative, file_pin):
            require(file_pin["commit"] == pin["carrier_commit"]
                    and file_pin["encoding"] == "raw"
                    and file_pin["path"].startswith(pin["publication_root"] + "/"),
                    "Selected acceptance carrier/path differs")
            raw = descriptor(repo, file_pin)
            if publication is not None:
                original_path = file_pin["path"][len(pin["publication_root"]) + 1:]
                require(publication["files"][original_path] ==
                        {"bytes": len(raw), "sha256": digest(raw)},
                        "Selected file is not bound by its actual publication")
            dest = provenance / safe_path(relative)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            return raw

        pub_raw = copy_selected("publication-manifest.json", pin["files"]["publication-manifest.json"])
        publication = json.loads(pub_raw)
        require(publication["status"] ==
                ["ONE_MODULE_THREE_ENDPOINTS_PASS", "ONE_MODULE_FIVE_ENDPOINTS_PASS"][selected_index]
                and publication["source_commit"] == pin["source_commit"]
                and str(publication["workflow_run"]) == pin["workflow_run"]
                and publication["validation_errors"] == [],
                "Selected actual publication identity or validation differs")
        entries = [entry for entry in publication["accepted_modules"] if entry["module"] == name]
        require(len(entries) == 1, "A genuine selected accepted-module entry is required")
        entry = entries[0]
        control_raw = copy_selected("control.json", pin["files"]["control.json"])
        old_control = json.loads(control_raw)
        runtime_raw = copy_selected("runtime-receipt.json", pin["files"]["runtime-receipt.json"])
        runtime = json.loads(runtime_raw)
        require(old_control["schema"] == pin["expected_control_schema"]
                and old_control["dependencies"] == pin["original_dependencies"]
                and set(old_control["dependencies"]) == expected_dependencies
                and old_control["dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies}
                and [row["module"] for row in old_control["modules"]] == pin["original_module_order"]
                and pin["original_module_order"] == [name]
                and all(old_control[key] == spec[key] for key in
                        ["toolchain", "checker_commit", "runtime"])
                and old_control["dependency_compilations"] == old_control["dependency_replays"] == 0,
                "Selected complete original import/runtime/target-order identities differ")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["native_processes_launched"] == 0
                and all(runtime[key] == spec["runtime"][key] for key in
                        ["manifest_sha256", "export_receipt_sha256"]),
                "Selected original runtime hydration differs")
        old_row = old_control["modules"][original_index]
        expected_imports = ([
            "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
            "P196.Direct196Nongrowth.NeighborSixElevenCuts",
        ] if selected_index == 0 else [
            "P196.Direct196Nongrowth.NeighborSixElevenCuts",
        ])
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == "batched",
                "Original selected direct imports or audit layout differ")
        require(old_row["endpoints"] == pin["expected_endpoints"]
                and old_row["type_examples"] == pin["expected_type_examples"]
                and old_row["audit_header"] == pin["expected_audit_header"]
                and old_row["original_source_commit"] == pin["original_source_commit"]
                and old_row["source_sha256"] == pin["expected_source_sha256"]
                and old_row["audit_sha256"] == pin["expected_audit_sha256"],
                "Exact original incoming mathematical source and intended types differ")
        raws = {rel: copy_selected(pin["folder"] + "/" + rel, file_pin)
                for rel, file_pin in pin["module_files"].items()}
        result = json.loads(raws["result.json"])
        require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == old_row["module"] == name
                and result["source_commit"] == pin["source_commit"]
                and str(result["workflow_run"]) == pin["workflow_run"]
                and result["control_sha256"] == digest(control_raw)
                and result["driver_sha256"] ==
                    publication["files"]["frozen-input/" + pin["driver_filename"]]["sha256"]
                and result["driver_sha256"] == old_control["files"][pin["driver_filename"]]["sha256"]
                and result["original_source_commit"] == old_row["original_source_commit"],
                "Selected actual module/control/driver origin differs")
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and len(result["endpoints"]) == [3, 5][selected_index]
                and result["explicit_type_examples"] == entry["explicit_type_examples"] ==
                    old_row["type_examples"]
                and result["full_type_examples"] == len(result["endpoints"])
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Selected actual endpoints, intended types or three-stage acceptance differs")
        require(json.loads(raws["evidence/control.json"]) == old_row,
                "Selected original per-module control differs")
        audit = old_row["audit_header"] + "\n".join(old_row["type_examples"]) + "\n"
        audit += "".join("#print axioms " + endpoint + "\n" for endpoint in result["endpoints"])
        require(raws["ImportedAudit.lean"] == audit.encode()
                and digest(raws["ImportedAudit.lean"]) == result["audit_sha256"] == old_row["audit_sha256"]
                and len(raws["ImportedAudit.lean"]) == old_row["audit_bytes"],
                "Selected original imported full-type audit differs")
        material = {}
        for suffix, kind in [(".lean", "source"), (".olean", "object")]:
            file_pin = pin[kind]
            require(file_pin["path"] == pin["publication_root"] +
                    "/actual-files/" + name.replace(".", "/") + suffix,
                    "Selected actual source/object path differs")
            raw = copy_selected("material/" + name.replace(".", "/") + suffix, file_pin)
            require(digest(raw) == result[kind + "_sha256"], "Selected actual material differs")
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            material[suffix] = raw
        require(len(material[".lean"]) == old_row["source_bytes"]
                and len(material[".olean"]) == result["object_bytes"],
                "Selected actual source/object size differs")
        reuse = json.loads(raws["evidence/dependency-reuse.json"])
        expected_prior = []
        require(reuse["original_dependencies"] == old_control["dependencies"]
                and reuse["accepted_prior_targets"] == expected_prior
                and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
                "Selected original imports or prior targets differ")
        require(len(result["records"]) == 3, "Three original native records required")
        for stage_index, stage in enumerate(["compile", "replay", "audit"]):
            record = json.loads(raws["evidence/" + stage + ".json"])
            work = Path(record["cwd"])
            source = work / (name.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit_path = work.parent / pin["folder"] / "ImportedAudit.lean"
            compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                        [checker, "-v", name],
                        [compiler, "-DwarningAsError=true", "-j1", str(audit_path)]]
            require(record == result["records"][stage_index]
                    and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index]
                    and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == helper.LIMITS
                    and record["source_sha256"] == result["source_sha256"]
                    and record["object_sha256"] == result["object_sha256"]
                    and record["object_bytes"] == len(material[".olean"])
                    and record["audit_source_sha256"] == result["audit_sha256"]
                    and record["dependency_reuse_sha256"] == digest(raws["evidence/dependency-reuse.json"])
                    and record["log_sha256"] == digest(raws["evidence/" + stage + ".log"]),
                    "Selected original strict/replay/audit receipt differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "Selected original replay/audit used a different object")
        require(helper.parse_axioms(raws["evidence/audit.log"].decode(), result["endpoints"])
                == result["axioms"], "Selected original imported axiom audit differs")
        restored[name] = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "acceptance_result_sha256": digest(raws["result.json"]),
            "acceptance_publication_sha256": digest(pub_raw),
            "acceptance_source_commit": result["source_commit"],
            "acceptance_workflow_run": result["workflow_run"],
            "acceptance_audit_sha256": result["audit_sha256"],
            "dependency_compilations": 0, "dependency_replays": 0,
        }
    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")
    return restored


