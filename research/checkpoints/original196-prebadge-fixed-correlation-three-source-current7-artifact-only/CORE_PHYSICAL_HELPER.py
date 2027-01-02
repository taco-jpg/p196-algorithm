def validate_literal_core_physical_copy(original):
    """Join the completed object-only transport to the same originally accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted LiteralCore physical copy: " + label)
    p = CORE_PROVIDER_SPEC
    require(PROVIDERS["accepted_core_physical_pins"] == CORE_PHYSICAL_PINS
            and set(CORE_PHYSICAL_PINS) == {"transport", "reconstruction", "physical_readback"}
            and p["qualification"]["physical_readback"] == CORE_PHYSICAL_PINS["physical_readback"]
            and p["qualification"]["transport_receipt"] == CORE_PHYSICAL_PINS["transport"]
            and p["qualification"]["root_reconstruction"] == CORE_PHYSICAL_PINS["reconstruction"],
            "exact completed physical evidence pins differ")
    d = {name: pinned_json(pin, "LiteralCore original object physical " + name)[0]
         for name, pin in CORE_PHYSICAL_PINS.items()}
    t, reconstruction, ph = d["transport"], d["reconstruction"], d["physical_readback"]
    r, a = original["original_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == "taco-jpg/p196-algorithm"
            and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == CORE_EVIDENCE_PINS["original_receipt"]
            and type(t["original_run"]) is int and str(t["original_run"]) == a["run_id"]
            and t["original_head"] == a["head"],
            "original accepted object/source/native-run join differs")
    require(t["current_run"] == "53243349998" and t["current_attempt"] == 1
            and t["current_head"] == "0b2b0d0b5567f5c74d624e83d36b4e5808a66369"
            and t["controller"]["git_blob"] == "7696fcac6ed72e0297536d555bb918362fb71c10"
            and t["manifest"]["git_blob"] == "26ca179333e3da8c9f4bd5ad5f3c5b1a56312ead",
            "exact separate transport original execution differs")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"]
            and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"]
            and t["package_member"] == carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
            "exact original archive/package/object carrier differs")
    meta = t["artifact_metadata"]
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"]
            and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"]
            and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"]
            and meta["workflow_run"]["id"] == t["original_run"]
            and meta["workflow_run"]["head_sha"] == t["original_head"],
            "actual artifact metadata differs")
    require(all(type(t[k]) is int and t[k] == 0 for k in (
                "compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "request_retries",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False
            and [q["method"] for q in t["requests"]] == ["GET"] * 4
            and [q["status"] for q in t["requests"]] == [200, 200, 302, 200]
            and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False],
            "object-only once transport and redirect authority differs")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,
                "http_requests":4,"http_seconds":20,"maximum_chunks":64,"members":16,
                "metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":4194304,"wall_seconds":180}
            and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 4194304
            and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384
            and t["chunk_count"] == 41,
            "bounded original transport limits differ")
    require(reconstruction["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "RAW_GIT"
            and reconstruction["run"] == 53243349998 and reconstruction["job"] == 164883533066
            and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"]
            and reconstruction["receipt"] == CORE_PHYSICAL_PINS["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == CORE_EVIDENCE_PINS["original_receipt"]
            and reconstruction["root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"]
            and reconstruction["all_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["no_new_mathematical_credit"] is True,
            "Root historical reconstruction and later physical-readback boundary differ")
    chunks = reconstruction["chunks"]
    require(len(chunks) == 41 and reconstruction["frames"] == 44
            and all(q["index"] == i + 1 and q["offset"] == i * 16384
                    and q["bytes"] == min(16384, p["object"]["bytes"] - i * 16384)
                    and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None
                    for i, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["object"]["bytes"],
            "all exact ordered chunk boundaries differ")
    require(ph["schema"] == "P196_EXACT_RAW_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1"
            and ph["repository"] == "taco-jpg/p196-algorithm"
            and ph["commit"] == "8143b65a1d46ce4d813a262671a8b9257053d57c"
            and ph["path"] == "research/checkpoints/original196-literal-core-object-once-transport01/object/"
                              + p["module"].replace(".", "/") + ".olean"
            and ph["mode"] == "RAW_GIT" and ph["object"] == p["object"]
            and ph["transport_receipt"] == CORE_PHYSICAL_PINS["transport"]
            and ph["root_reconstruction"] == CORE_PHYSICAL_PINS["reconstruction"]
            and ph["original_PASS_receipt"] == CORE_EVIDENCE_PINS["original_receipt"]
            and ph["Root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"]
            and ph["all_decoded_bytes_equal"] is True and ph["proof_credit_added"] is False,
            "later complete supported physical readback differs")
    response = ph["supported_full_base64_response"]
    payload = response["structuredContent"]
    require(response["isError"] is False and payload["encoding"] == "base64"
            and payload["sha"] == p["object"]["git_blob"],
            "complete supported Git payload response differs")
    raw = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(raw, p["object"], "LiteralCore full supported physical object readback")
    require(p["transport"] == {"kind":"RAW_GIT","payload":p["object"]},
            "current exact retained RAW_GIT route differs")
    return d

