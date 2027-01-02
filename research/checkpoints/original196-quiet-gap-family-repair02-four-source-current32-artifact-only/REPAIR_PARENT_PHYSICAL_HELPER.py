def validate_repair_parent_physical_copies(original_evidence):
    """Verify both later exact RAW transports against the accepted originals."""
    global REPAIR_PARENT_COPIES_VALIDATED
    REPAIR_PARENT_COPIES_VALIDATED = False
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted repair-parent physical copy: " + label)
    result = {}
    for index, p in enumerate(REPAIR_PARENT_PROVIDER_SPECS):
        role = ("inverse", "residue")[index]
        pins, plan = REPAIR_PARENT_PHYSICAL_PINS[role], REPAIR_PARENT_COPY_POLICY["physical"][role]
        d = {name: pinned_json(pin, role + " physical " + name)[0]
             for name, pin in pins.items()}
        t, tm, rc, ph, q = (d[k] for k in
            ("transport_receipt", "transport_manifest", "reconstruction", "physical_response", "qualification"))
        original = original_evidence[role + "_receipt"]
        carrier = original["compile_carrier"]
        need(tm["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_MANIFEST_V1"
             and tm["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT"
             and tm["repository"] == REPO and tm["prefix"] == plan["prefix"]
             and tm["workflow_path"] == plan["workflow_path"]
             and tm["controller"] == plan["controller"] and tm["limits"] == plan["limits"]
             and tm["distinct_root_review"] == plan["root_review"]
             and tm["source"] == p["source"] and tm["object"] == p["object"]
             and tm["original_receipt"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_receipt"]
             and tm["root_adoption"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_adoption"]
             and tm["no_proof_execution"] is True and tm["allowed_members"] == plan["allowed_members"],
             "exact frozen original-object transport authority")
        for key in ("artifact_id", "artifact_name", "outer_archive", "package", "package_member"):
            need(tm[key] == t[key] == carrier[key], "original carrier " + key)
        need(tm["original_run"] == t["original_run"] == REPAIR_PARENT_COPY_POLICY["original"]["run"]
             and tm["original_head"] == t["original_head"] == REPAIR_PARENT_COPY_POLICY["original"]["head"]
             and tm["object_member"] == t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
             "original run and sole object member")
        need(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
             and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
             and t["repository"] == REPO and t["source"] == p["source"] and t["object"] == p["object"]
             and t["current_run"] == str(plan["run"]) and t["current_attempt"] == 1 and t["current_head"] == plan["head"]
             and t["manifest"] == pins["transport_manifest"] and t["controller"] == plan["controller"]
             and t["original_full_PASS_receipt"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_receipt"]
             and t["Root_adoption"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_adoption"]
             and t["limits"] == plan["limits"] and 0 <= t["elapsed_seconds"] < plan["limits"]["wall_seconds"],
             "exact successful later transport receipt")
        need([(x["label"], x["method"], x["status"], x["authorization_attached"]) for x in t["requests"]] ==
             [("activation_commit", "GET", 200, True), ("artifact_metadata", "GET", 200, True),
              ("artifact_zip", "GET", 302, True), ("signed_artifact_zip", "GET", 200, False)]
             and t["requests"][-1]["bytes"] == carrier["outer_archive"]["bytes"]
             and t["signed_redirect_authorization_forwarded"] is False,
             "exact four requests and separated redirect authorization")
        for key in ("compiler_invocations", "checker_invocations", "source_entries",
                    "original_job_log_endpoint_reads", "repository_mutations", "provider_rebuilds",
                    "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"):
            need(type(t[key]) is int and t[key] == 0, "transport zero counter " + key)
        metadata = t["artifact_metadata"]
        need(metadata["id"] == carrier["artifact_id"] and metadata["name"] == carrier["artifact_name"]
             and metadata["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and metadata["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and metadata["expired"] is False
             and metadata["workflow_run"]["id"] == REPAIR_PARENT_COPY_POLICY["original"]["run"]
             and metadata["workflow_run"]["head_sha"] == REPAIR_PARENT_COPY_POLICY["original"]["head"]
             and metadata["workflow_run"]["head_branch"] == BRANCH,
             "exact original compile artifact metadata")
        need(sorted(x["name"] for x in t["tar_members"]) == plan["allowed_members"]
             and len(t["tar_members"]) <= plan["limits"]["members"]
             and t["tar_bytes"] <= plan["limits"]["tar_bytes"]
             and [x for x in t["tar_members"] if x["name"] == tm["object_member"]] ==
                 [{"bytes": p["object"]["bytes"], "name": tm["object_member"]}]
             and t["chunk_bytes"] == plan["chunk_bytes"] and t["chunk_count"] == plan["chunks"]
             and t["chunk_count"] <= plan["limits"]["maximum_chunks"],
             "bounded archive member and complete RAW chunk count")
        need(rc["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1" and rc["mode"] == "RAW_GIT"
             and rc["run"] == plan["run"] and rc["job"] == plan["job"] and rc["head"] == plan["head"]
             and rc["object"] == p["object"] and rc["receipt"] == pins["transport_receipt"]
             and rc["manifest"] == pins["transport_manifest"]
             and rc["original_receipt"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_receipt"]
             and rc["root_adoption"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_adoption"]
             and rc["frames"] == plan["frames"] and len(rc["chunks"]) == plan["chunks"]
             and rc["all_byte_hashes_exact"] is True and rc["physical_readback_pending"] is True
             and rc["no_new_mathematical_credit"] is True,
             "historical reconstruction record without changing its pending flag")
        need(q["request"] == {"repository_full_name": REPO, "path": plan["path"],
                             "ref": plan["commit"], "encoding": "base64"}
             and ph.get("isError") is False,
             "complete supported physical readback request")
        content = ph["structuredContent"]
        need(content["encoding"] == "base64" and content["sha"] == p["object"]["git_blob"]
             and type(content["content"]) is str
             and content["display_url"] == "https://github.com/" + REPO + "/blob/" + plan["commit"] + "/" + plan["path"],
             "literal physical base64 response metadata")
        raw = base64.b64decode("".join(content["content"].split()), validate=True)
        checked(raw, p["object"], role + " physically recovered exact RAW object")
        for index, chunk in enumerate(rc["chunks"]):
            expected_bytes = plan["chunk_bytes"] if index + 1 < plan["chunks"] else plan["last_chunk_bytes"]
            piece = raw[index * plan["chunk_bytes"]:index * plan["chunk_bytes"] + expected_bytes]
            need(chunk["index"] == index + 1 and chunk["offset"] == index * plan["chunk_bytes"]
                 and chunk["bytes"] == len(piece) == expected_bytes
                 and chunk["sha256"] == hashlib.sha256(piece).hexdigest(),
                 "reconstructed original object chunk")
        need(q["schema"] == "P196_ACCEPTED_OBJECT_PHYSICAL_QUALIFICATION_V1"
             and q["status"] == "FULL_SUPPORTED_RAW_GIT_OBJECT_READBACK_QUALIFIED"
             and q["module"] == p["module"] and q["source"] == p["source"] and q["object"] == p["object"]
             and q["decoded_full_object"] == p["object"] and q["all_bytes_sha256_git_exact"] is True
             and q["original_receipt"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_receipt"]
             and q["root_adoption"] == REPAIR_PARENT_ORIGINAL_PINS[role + "_adoption"]
             and q["transport_receipt"] == pins["transport_receipt"]
             and q["reconstruction"] == pins["reconstruction"]
             and q["full_supported_response"] == pins["physical_response"]
             and q["compiler_replays"] == q["checker_replays"] == q["source_entries"] == 0
             and q["new_theorem_credit"] is False,
             "completed original-object physical qualification without theorem credit")
        need(p["status"] == "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_RAW_COPY"
             and p["transport"] == {"kind": "RAW_GIT", "payload": p["object"]}
             and p["transport_receipt"] == pins["transport_receipt"]
             and p["physical_readback"] == pins["physical_response"]
             and p["materialization"] == pins["reconstruction"]
             and p["physical_qualification"] == pins["qualification"]
             and p["physical_path"] == plan["path"] and p["physical_commit"] == plan["commit"]
             and p["original_transport_manifest"] == pins["transport_manifest"]
             and p["physical_copy_available"] is True
             and p["compiler_invocations_in_current_context"] == p["checker_replays_in_current_context"] == 0,
             "current copied-provider qualification")
        result[role] = d
    REPAIR_PARENT_COPIES_VALIDATED = True
    return result

