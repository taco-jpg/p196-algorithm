def validate_observation_part02_physical_copy(original):
    """Join the completed bounded compressed transport to the same accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted ObservationPart02 physical copy: " + label)
    require(OBSERVATION_COPY_VALIDATED is True, "original mathematical qualification precedes physical validation")
    p = OBSERVATION_PROVIDER_SPECS[1]
    execution = OBSERVATION_TRANSPORT_EXECUTIONS[1]
    d = {name: pinned_json(pin, "ObservationPart02 original object physical " + name)[0]
         for name, pin in OBSERVATION_PHYSICAL_PINS[1].items()}
    t, reconstruction, ph, descriptor = d["transport"], d["reconstruction"], d["physical_readback"], d["descriptor"]
    r, a = original["part02_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    meta = t["artifact_metadata"]
    chunks = reconstruction["chunks"]
    response = ph["full_file_readback"]
    payload = response["structuredContent"]
    require(PROVIDERS["accepted_observation_physical_pins"][1] == OBSERVATION_PHYSICAL_PINS[1] and set(OBSERVATION_PHYSICAL_PINS[1]) == {"transport", "reconstruction", "physical_readback", "descriptor", "descriptor_physical"} and p["qualification"]["physical_readback"] == OBSERVATION_PHYSICAL_PINS[1]["physical_readback"] and p["qualification"]["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[1]["transport"] and p["qualification"]["root_reconstruction"] == OBSERVATION_PHYSICAL_PINS[1]["reconstruction"], "exact physical pins and original proof qualifier")
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1" and t["status"] == "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION" and t["repository"] == "taco-jpg/p196-algorithm" and t["source"] == p["source"] and t["object"] == p["object"] and t["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"] and t["original_full_PASS_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"] and type(t["original_run"]) is int and t["original_run"] == a["run"] and t["original_head"] == a["head"], "actual object-only compressed receipt")
    require(t["current_run"] == str(execution["run"]) and t["current_attempt"] == 1 and t["current_head"] == execution["head"] and t["controller"]["git_blob"] == execution["controller"]["git_blob"] and t["manifest"]["git_blob"] == execution["manifest"]["git_blob"], "actual separate transport execution")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"] and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"] and t["package_member"] == carrier["package_member"] and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean", "exact original donor carrier")
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"] and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"] and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"] and meta["workflow_run"]["id"] == t["original_run"] and meta["workflow_run"]["head_sha"] == t["original_head"], "complete actual artifact metadata")
    require(all(type(t[k]) is int and t[k] == 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries", "original_job_log_endpoint_reads", "repository_mutations", "request_retries", "archive_extractions_to_filesystem", "non_object_tar_file_contents_read")) and t["signed_redirect_authorization_forwarded"] is False, "zero transport proof endpoint and mutation counters")
    require([q["method"] for q in t["requests"]] == ["GET"] * 4 and [q["status"] for q in t["requests"]] == [200, 200, 302, 200] and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False] and [q["label"] for q in t["requests"]] == ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"], "exact four GET and redirect authorization")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,"http_requests":4,"http_seconds":20,"maximum_chunks":256,"members":16,"metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":16777216,"wall_seconds":180} and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 16777216 and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384 and t["chunk_count"] == execution["chunk_count"], "unchanged bounded zlib transport limits")
    require(t["output_transport"] == {"algorithm":"zlib","kind":"BOUNDED_ZLIB_GIT","level":9,"maximum_decoded_bytes":p["object"]["bytes"] + 1,"maximum_payload_bytes":4194304,"wbits":15} and t["compressed_roundtrip_verified"] is True and t["compressed_payload"] == p["transport"]["payload"] and t["descriptor"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"], "exact compressed transport mode and roundtrip")
    require(descriptor["schema"] == "p196-exact-zlib-object-carrier-v1" and descriptor["algorithm"] == "zlib" and descriptor["byte_verification"] == "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED" and descriptor["object"] == p["object"] and descriptor["compressed"] == p["transport"]["payload"] and descriptor["original_full_PASS_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"] and descriptor["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"] and descriptor["original_path"] == t["extracted_member"] and descriptor["payload_path"] == "object/" + p["object"]["git_blob"] + ".olean.zlib", "descriptor exact raw and payload original provenance")
    require(reconstruction["schema"] == "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1" and reconstruction["mode"] == "BOUNDED_ZLIB_GIT" and reconstruction["run"] == execution["run"] and reconstruction["job"] == execution["job"] and reconstruction["head"] == t["current_head"] and reconstruction["object"] == p["object"] and reconstruction["compressed_payload"] == p["transport"]["payload"] and reconstruction["descriptor"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"] and reconstruction["receipt"] == OBSERVATION_PHYSICAL_PINS[1]["transport"] and reconstruction["manifest"] == t["manifest"] and reconstruction["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"] and reconstruction["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"], "Root reconstructed exact original compressed transport")
    require(reconstruction["all_compressed_byte_hashes_exact"] is True and reconstruction["physical_readback_pending"] is True and reconstruction["raw_git_availability_asserted"] is False and reconstruction["no_new_mathematical_credit"] is True, "historical reconstruction availability qualification")
    require(len(chunks) == execution["chunk_count"] and reconstruction["frames"] == execution["frames"] and all(q["index"] == i + 1 and q["offset"] == i * 16384 and q["bytes"] == min(16384, p["transport"]["payload"]["bytes"] - i * 16384) and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None for i, q in enumerate(chunks)) and sum(q["bytes"] for q in chunks) == p["transport"]["payload"]["bytes"], "all46 exact compressed chunk boundaries")
    require(ph["schema"] == "ROOT361_EXACT_ORIGINAL_OBJECT_ZLIB_GIT_PHYSICAL_CUSTODY_V1"
            and ph["status"] == "FULL_PHYSICAL_READBACK_VERIFIED" and ph["repository"] == REPO
            and ph["mode"] == "BOUNDED_ZLIB_GIT" and ph["source"] == p["source"] and ph["object"] == p["object"]
            and ph["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"]
            and ph["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and ph["transport_manifest"] == t["manifest"]
            and ph["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[1]["transport"]
            and ph["reconstruction"] == OBSERVATION_PHYSICAL_PINS[1]["reconstruction"]
            and ph["transport_run"] == execution["run"] and ph["transport_job"] == execution["job"]
            and ph["transport_head"] == execution["head"]
            and ph["physical_commit"] == execution["payload_commit"]
            and ph["physical_path"] == execution["payload_path"]
            and ph["full_base64_decoded_payload_identity"] == p["transport"]["payload"]
            and ph["compressed_payload"] == p["transport"]["payload"]
            and ph["descriptor"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"]
            and ph["descriptor_path"] == execution["descriptor_path"]
            and ph["original_uncompressed_object"] == p["object"]
            and ph["all_payload_bytes_exact"] is True
            and ph["reconstruction_historical_pending_flag_preserved"] is True
            and ph["new_proof_execution"] is False and ph["original_endpoint_calls"] == 1
            and ph["original_transport_bounded_decompression_roundtrip_verified"] is True
            and ph["raw_git_availability_asserted"] is False
            and ph["future_provider_gate_must_repeat_bounded_decompression"] is True
            and ph["binary_create_response"]["isError"] is False
            and ph["binary_create_response"]["structuredContent"] == {"sha": p["transport"]["payload"]["git_blob"]},
            "complete supported zlib physical custody and separate transport-log count differ")
    dp = d["descriptor_physical"]
    dr = dp["full_response"]
    require(dp["physical_commit"] == execution["payload_commit"]
            and dp["path"] == execution["descriptor_path"]
            and dp["expected"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"]
            and dp["all_bytes_exact"] is True and dr["isError"] is False
            and dr["structuredContent"]["encoding"] == "utf-8"
            and dr["structuredContent"]["sha"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"]["git_blob"]
            and json.loads(dr["structuredContent"]["content"]) == descriptor,
            "complete descriptor physical readback differs")
    checked(dr["structuredContent"]["content"].encode(), OBSERVATION_PHYSICAL_PINS[1]["descriptor"],
            "ObservationPart02 exact physical descriptor text")
    require(response["isError"] is False and payload["encoding"] == "base64" and payload["sha"] == p["transport"]["payload"]["git_blob"], "complete supported physical response wrapper")
    require(p["transport"] == {"kind":"BOUNDED_ZLIB_GIT","descriptor":OBSERVATION_PHYSICAL_PINS[1]["descriptor"],"payload":t["compressed_payload"],"maximum_decoded_bytes":p["object"]["bytes"] + 1}, "exact bounded copied route")
    compressed = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(compressed, p["transport"]["payload"], "ObservationPart02 full supported physical compressed readback")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(compressed, p["transport"]["maximum_decoded_bytes"])
    require(len(raw) == p["object"]["bytes"] and decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
            "bounded raw stream length/eof/trailing-data guard")
    checked(raw, p["object"], "ObservationPart02 full exact decompressed original object")
    return d
