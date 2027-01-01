def validate_accepted_collision_originals(available):
    """Validate the two original PASS records; transport remains a separate gate."""
    keys = {"module", "source", "object", "imports",
            "original_target_index", "original_receipt"}
    order = [
        "P196.OriginalCountObserver.CorrelatedPredecessors",
        "P196.OriginalCountObserver.CorrelatedPredecessorEquality",
        "P196.OriginalCountObserver.CarryParityFactor",
        "P196.OriginalCountObserver.FixedDepthTwoBase",
        "P196.OriginalCountObserver.FullDepthTwoCountTenObstruction",
    ]
    rows = PROVIDERS["compiled_proof_providers"]
    copied = {p["module"]: p for p in PROVIDERS["accepted_pairs"]}
    if (len(COLLISION_PROVIDER_SPECS) != 2 or len(rows) != 5
            or [p["module"] for p in rows] != order
            or len(copied) != 12 or len(available) != 15
            or available != set(copied) | set(order[:3])
            or any(set(p) != keys for p in COLLISION_PROVIDER_SPECS)
            or [p["module"] for p in COLLISION_PROVIDER_SPECS] != order[3:]
            or [p["original_target_index"] for p in COLLISION_PROVIDER_SPECS] != [2, 5]):
        raise RuntimeError("Collision originals require the exact validated current15 context")
    for p, row in zip(COLLISION_PROVIDER_SPECS, rows[3:]):
        if (any(row[k] != p[k] for k in ("module", "source", "object", "imports"))
                or row["original_receipt"] != p["original_receipt"]
                or p["module"] in available or any(i not in available for i in p["imports"])
                or type(p["original_target_index"]) is not int):
            raise RuntimeError("Collision original provider association differs")
    pins = {
        "base_receipt": COLLISION_PROVIDER_SPECS[0]["original_receipt"],
        "physical_receipt": COLLISION_PROVIDER_SPECS[1]["original_receipt"],
        "root_adoption": {
            "bytes": 21275,
            "sha256": "d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e",
            "git_blob": "cfdf42434a16571024baa7395ce68ef7ea2ff844",
        },
    }
    evidence = PROVIDERS["accepted_collision_original_evidence"]
    if COLLISION_EVIDENCE_PINS != pins or set(evidence) != set(pins):
        raise RuntimeError("Collision originals require exactly both receipts and Root adoption")
    decoded = {}
    for name, pin in pins.items():
        entry = evidence[name]
        if (set(pin) != {"bytes", "sha256", "git_blob"}
                or set(entry) != {"identity", "full_text"} or entry["identity"] != pin):
            raise RuntimeError("Collision original evidence identity differs")
        raw = entry["full_text"].encode("utf-8")
        checked(raw, pin, "Accepted collision original " + name)
        decoded[name] = json.loads(raw)
    passed = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
    adoption = decoded["root_adoption"]
    if (adoption["schema"] != "ROOT361_NATIVE_SIX_PARTIAL_ADOPTION_V1"
            or adoption["status"] != "ADOPT_TWO_FULL_PASS_PRESERVE_TWO_REJECTIONS_TWO_UNENTERED"
            or type(adoption["run_id"]) is not int or adoption["run_id"] != 53192185183
            or type(adoption["job_id"]) is not int or adoption["job_id"] != 164719864448
            or type(adoption["run_attempt"]) is not int or adoption["run_attempt"] != 1
            or adoption["head"] != "63bde8be6331babdc23a702813b3567f464e534c"
            or [r["target"] for r in adoption["adopted"]] != [2, 5]
            or [r["module"] for r in adoption["adopted"]] != order[3:]
            or adoption["accepted_receipts"] != [pins["base_receipt"], pins["physical_receipt"]]
            or adoption["check_count"] != 55 or len(adoption["checks"]) != 55
            or any(c["passed"] is not True for c in adoption["checks"])
            or [r["source"]["git_blob"] for r in adoption["rejected"]] != [
                "52a20d0ab91c4eaf509007603a416f1876ab014e",
                "595341b060a99fa758a1d9ccd1f08f0e79ccc003"]
            or [r["source"]["git_blob"] for r in adoption["unentered"]] != [
                "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c",
                "bb74ce90df3360b483ac3db167bcdabd4175ba3e"]
            or any(type(r["invocations"]) is not int or r["invocations"] != 0
                   or r["status"] != "UNENTERED_BLOCKED"
                   or r["verification_status"] is not None or r["original_entry"] is not None
                   for r in adoption["unentered"])):
        raise RuntimeError("Exact original SIX partial adoption differs")
    audit_names = [
        ["P196.OriginalCountObserver.FixedDepthTwoBase.observer"],
        [
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.seed_is_original196",
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.terminal_is_original_bad",
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.one_switch_impossible",
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.necessary_switch_separation",
        ],
    ]
    original_bindings = [
        ("d869115f6e264e489775b71a73ed6ea73043b293",
         {"bytes": 9367,
          "sha256": "846d4c08c097c34f4f7b16bef78e9f800a516c118622cc6e4a5f9c8d31b33d7f",
          "git_blob": "fbe76938ff7a0d0b1f4d89486eb9da81ff742fcb"}),
        ("c6b10383cd8087fe2945a795e3a7c2be85415281",
         {"bytes": 9732,
          "sha256": "4d948692cba6462cea1f1de8e78c8c5d7e5fdadbfd7fa95c9781584dc79fe657",
          "git_blob": "58f3264f5ffa0597433c79044ef50ebbbba7a74f"}),
    ]
    for i, name in enumerate(("base_receipt", "physical_receipt")):
        p, r, adopted = COLLISION_PROVIDER_SPECS[i], decoded[name], adoption["adopted"][i]
        audits = audit_names[i]
        if (r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1" or r["module"] != p["module"]
                or r["source"] != p["source"] or r["source_after"] != p["source"]
                or r["object"] != p["object"] or r["imports"] != p["imports"]
                or type(r["source_catalog_index"]) is not int
                or r["source_catalog_index"] != p["original_target_index"] - 1
                or r["source_commit"] != adoption["head"]
                or r["input_manifest"] != adoption["manifest"]
                or type(r["invocations"]) is not int or r["invocations"] != 1
                or r["status"] != passed or r["verification_status"] != passed
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or r["source_entry_claim_created"] is not True
                or r["root_original_binding_exists"] is not True
                or r["root_original_binding_validated"] is not True
                or r["source_entry_claim_created_by_runner"] is not False
                or r["local_exclusive_intent_created"] is not True
                or r["compile_preserved_before_checker"] is not True
                or r["provider_source_objects_unchanged"] is not True
                or type(r["accepted_provider_compiles"]) is not int or r["accepted_provider_compiles"] != 0
                or type(r["accepted_provider_replays"]) is not int or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(audits)
                or r["expected_imported_axiom_reports"] != len(audits)
                or r["expected_existing_api_type_checks"] != []
                or not r["object_versions"]
                or any(v["identity"] != p["object"] for v in r["object_versions"])):
            raise RuntimeError("Original collision three-gate qualification differs")
        checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Original collision source")
        literal_imports = [line[7:] for line in r["exact_source_utf8"].splitlines()
                           if line.startswith("import ")]
        if literal_imports != p["imports"]:
            raise RuntimeError("Original collision literal imports differ")
        audit_source = "import " + p["module"] + "\n\n" + "\n\n".join(
            "#print axioms " + theorem for theorem in audits) + "\n"
        types = r["imported_api_type_checks"]
        if (r["imported_audit_source_utf8"] != audit_source or types["names"] != []
                or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"
                or types["passed"] is not True):
            raise RuntimeError("Original collision imported audit differs")
        checked(audit_source.encode("utf-8"), types["source"], "Original collision audit identity")
        if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Original collision stage set differs")
        for stage in r["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                    or stage["wall_timeout"] is not False):
                raise RuntimeError("Original collision stage did not pass")
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode("utf-8"), stage[stream + "_identity"],
                        "Original collision " + stream)
        if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
            raise RuntimeError("Original collision checker module differs")
        axioms = ["propext"] if i == 0 else []
        expected_audit = {
            "passed": True,
            "reports": [{"name": theorem, "axioms": axioms} for theorem in audits],
            "expected": audits,
        }
        audit_stdout = "".join(
            "'" + theorem + "' depends on axioms: [propext]\n" if i == 0 else
            "'" + theorem + "' does not depend on any axioms\n" for theorem in audits)
        if (r["inline_axiom_audit"] != expected_audit
                or r["imported_axiom_audit"] != expected_audit
                or r["stages"]["compile"]["stdout"] != audit_stdout
                or r["stages"]["imported_axiom_audit"]["stdout"] != audit_stdout):
            raise RuntimeError("Original collision exact ordered axioms differ")
        runtime = r["runtime_integrity_before"]
        if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
                or runtime["standard_object_count"] != 1471
                or runtime["standard_catalog"]["git_blob"] != "c61513526f4dbc8d56dbc2e006df20a49d046dfc"
                or runtime["lean_sha256"] != "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
                or runtime["checker_identity"]["git_blob"] != "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"):
            raise RuntimeError("Original collision runtime qualification differs")
        entry, binding = r["original_entry"], r["original_entry"]["binding"]
        path = ("research/checkpoints/ffba-left-tail-verified52/original_source_entries/"
                + p["source"]["git_blob"] + ".json")
        if (entry["commit"] != original_bindings[i][0]
                or entry["binding_identity"] != original_bindings[i][1]
                or entry["binding_path"] != path or entry["created_by_this_controller"] is not False
                or entry["readback_complete"] is not True or entry["repository_write_by_runner"] is not False
                or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
                or binding["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
                or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
                or binding["repository"] != "taco-jpg/p196-algorithm"
                or type(binding["run_id"]) is not str or binding["run_id"] != str(adoption["run_id"])
                or type(binding["run_attempt"]) is not int or binding["run_attempt"] != 1
                or binding["job_id"] != adoption["job_id"] or binding["head"] != adoption["head"]
                or binding["module"] != p["module"] or binding["source"] != p["source"]
                or binding["ordered_audits"] != audits or binding["manifest"] != adoption["manifest"]
                or binding["max_original_compiler_entries"] != 1
                or binding["fresh_dependency_policy"] !=
                   "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
            raise RuntimeError("Original collision entry binding differs")
        plans = binding["direct_project_dependency_plan"]
        resolved = entry["resolved_project_providers_before_entry"]
        if len(plans) != len(p["imports"]) or len(resolved) != len(plans):
            raise RuntimeError("Original collision direct-import plan differs")
        for imported, plan, edge in zip(p["imports"], plans, resolved):
            provider = copied[imported]
            wanted = {"kind": "COPIED_EXACT_PROVIDER", "module": imported,
                      "source": provider["source"], "object": provider["object"]}
            if plan != wanted or edge != dict(wanted, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"):
                raise RuntimeError("Original collision copied prerequisite differs")
        if (adopted["target"] != p["original_target_index"] or adopted["module"] != p["module"]
                or adopted["source"] != p["source"] or adopted["object"] != p["object"]
                or adopted["audits"] != audits or adopted["status"] != passed
                or adopted["compile_carrier"] != r["compile_carrier"]
                or adopted["final_carrier"] != r["final_carrier"]
                or any(r[k]["immutable_overwrite"] is not False
                       for k in ("compile_carrier", "final_carrier"))):
            raise RuntimeError("Root collision result association differs")
    return decoded
