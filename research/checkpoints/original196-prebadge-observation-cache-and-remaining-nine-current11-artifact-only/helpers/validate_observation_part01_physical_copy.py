def validate_observation_part01_physical_copy(original):
    """Join the completed object-only transport to the same originally accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted ObservationPart01 physical copy: " + label)
    require(OBSERVATION_COPY_VALIDATED is True, "original mathematical qualification precedes physical validation")
    p = OBSERVATION_PROVIDER_SPECS[0]
    execution = OBSERVATION_TRANSPORT_EXECUTIONS[0]
    require(PROVIDERS["accepted_observation_physical_pins"][0] == OBSERVATION_PHYSICAL_PINS[0]
            and set(OBSERVATION_PHYSICAL_PINS[0]) == {"transport", "reconstruction", "physical_readback"}
            and p["qualification"]["physical_readback"] == OBSERVATION_PHYSICAL_PINS[0]["physical_readback"]
            and p["qualification"]["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[0]["transport"]
            and p["qualification"]["root_reconstruction"] == OBSERVATION_PHYSICAL_PINS[0]["reconstruction"],
            "exact completed physical evidence pins differ")
    d = {name: pinned_json(pin, "ObservationPart01 original object physical " + name)[0]
         for name, pin in OBSERVATION_PHYSICAL_PINS[0].items()}
    t, reconstruction, ph = d["transport"], d["reconstruction"], d["physical_readback"]
    r, a = original["part01_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == "taco-jpg/p196-algorithm"
            and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and type(t["original_run"]) is int and t["original_run"] == a["run"]
            and t["original_head"] == a["head"],
            "original accepted object/source/native-run join differs")
    require(t["current_run"] == str(execution["run"]) and t["current_attempt"] == 1
            and t["current_head"] == execution["head"]
            and t["controller"]["git_blob"] == execution["controller"]["git_blob"]
            and t["manifest"]["git_blob"] == execution["manifest"]["git_blob"],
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
            and t["chunk_count"] == execution["chunk_count"],
            "bounded original transport limits differ")
    require(reconstruction["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "RAW_GIT"
            and reconstruction["run"] == execution["run"] and reconstruction["job"] == execution["job"]
            and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"]
            and reconstruction["receipt"] == OBSERVATION_PHYSICAL_PINS[0]["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and reconstruction["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and reconstruction["all_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["no_new_mathematical_credit"] is True,
            "Root historical reconstruction and later physical-readback boundary differ")
    chunks = reconstruction["chunks"]
    require(len(chunks) == execution["chunk_count"] and reconstruction["frames"] == execution["frames"]
            and all(q["index"] == i + 1 and q["offset"] == i * 16384
                    and q["bytes"] == min(16384, p["object"]["bytes"] - i * 16384)
                    and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None
                    for i, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["object"]["bytes"],
            "all exact ordered chunk boundaries differ")
    require(ph["schema"] == "ROOT361_EXACT_ORIGINAL_OBJECT_RAW_GIT_PHYSICAL_CUSTODY_V1"
            and ph["status"] == "FULL_PHYSICAL_READBACK_VERIFIED" and ph["repository"] == REPO
            and ph["mode"] == "RAW_GIT" and ph["source"] == p["source"] and ph["object"] == p["object"]
            and ph["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and ph["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and ph["transport_manifest"] == t["manifest"]
            and ph["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[0]["transport"]
            and ph["reconstruction"] == OBSERVATION_PHYSICAL_PINS[0]["reconstruction"]
            and ph["transport_run"] == execution["run"] and ph["transport_job"] == execution["job"]
            and ph["transport_head"] == execution["head"]
            and ph["physical_commit"] == execution["payload_commit"]
            and ph["physical_path"] == execution["payload_path"]
            and ph["full_base64_decoded_payload_identity"] == p["object"]
            and ph["full_decoded_identity"] == p["object"]
            and ph["all_payload_bytes_exact"] is True and ph["all_bytes_exact"] is True
            and ph["reconstruction_historical_pending_flag_preserved"] is True
            and ph["new_proof_execution"] is False and ph["original_endpoint_calls"] == 1
            and ph["binary_create_response"]["isError"] is False
            and ph["binary_create_response"]["structuredContent"] == {"sha": p["object"]["git_blob"]},
            "complete supported RAW physical custody and separate transport-log count differ")
    response = ph["full_file_readback"]
    payload = response["structuredContent"]
    require(response["isError"] is False and payload["encoding"] == "base64"
            and payload["sha"] == p["object"]["git_blob"],
            "complete supported Git payload response differs")
    raw = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(raw, p["object"], "ObservationPart01 full supported physical object readback")
    require(p["transport"] == {"kind":"RAW_GIT","payload":p["object"]},
            "current exact retained RAW_GIT route differs")
    return d
