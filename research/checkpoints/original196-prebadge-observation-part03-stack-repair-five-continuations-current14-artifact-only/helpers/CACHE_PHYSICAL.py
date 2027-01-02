def validate_observation_cache_physical_copies(original):
    """Retain Root's completed physical readback and repeat exact bounded decoding."""
    global CACHE_PHYSICAL_VALIDATED
    CACHE_PHYSICAL_VALIDATED = False
    def require(ok, why):
        if not ok:
            raise RuntimeError("Accepted Observation cache physical copies: " + why)
    require(CACHE_COPY_VALIDATED is True, "original three-gate qualification must precede transport")
    require(PROVIDERS["accepted_cache_physical_pins"] == CACHE_PHYSICAL_PINS
        and len(CACHE_PHYSICAL_PINS) == len(CACHE_TRANSPORT_EXECUTIONS) == len(CACHE_PROVIDER_SPECS) == 3,
        "three exact physical input sets")
    results = []
    names = ["cache_terminal_receipt", "cache_middle_receipt", "cache_start_receipt"]
    for i, (p, pins, execution) in enumerate(zip(CACHE_PROVIDER_SPECS, CACHE_PHYSICAL_PINS, CACHE_TRANSPORT_EXECUTIONS)):
        require(set(pins) == {"transport", "reconstruction", "physical_readback", "descriptor"}
            and p["qualification"]["physical_readback"] == pins["physical_readback"]
            and p["qualification"]["transport_receipt"] == pins["transport"]
            and p["qualification"]["root_reconstruction"] == pins["reconstruction"],
            "exact physical proof-to-transport joins " + str(i))
        d = {name: pinned_json(pin, "Cache physical " + str(i) + "/" + name)[0] for name, pin in pins.items()}
        t, reconstruction, ph, descriptor = d["transport"], d["reconstruction"], d["physical_readback"], d["descriptor"]
        r, a = original[names[i]], original["Root_adoption"]
        carrier, meta, chunks = r["compile_carrier"], t["artifact_metadata"], reconstruction["chunks"]
        require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"
            and t["repository"] == REPO and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == CACHE_EVIDENCE_PINS[names[i]]
            and type(t["original_run"]) is int and t["original_run"] == a["run"] and t["original_head"] == a["head"],
            "actual original-object-only transport " + str(i))
        require(t["current_run"] == str(execution["run"]) and t["current_attempt"] == 1
            and t["current_head"] == execution["head"] and t["controller"] == execution["controller"]
            and t["manifest"] == execution["manifest"], "separate exact transport execution " + str(i))
        require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"]
            and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"]
            and t["package_member"] == carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
            "same original compiled object carrier " + str(i))
        require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"] and meta["expired"] is False
            and meta["size_in_bytes"] == t["outer_archive"]["bytes"]
            and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"]
            and meta["workflow_run"]["id"] == t["original_run"]
            and meta["workflow_run"]["head_sha"] == t["original_head"], "original donor metadata " + str(i))
        require(all(type(t[k]) is int and t[k] == 0 for k in ("compiler_invocations", "checker_invocations",
            "provider_rebuilds", "source_entries", "original_job_log_endpoint_reads", "repository_mutations",
            "request_retries", "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False, "zero proof replay and original endpoint reads " + str(i))
        require([q["method"] for q in t["requests"]] == ["GET"] * 4
            and [q["status"] for q in t["requests"]] == [200, 200, 302, 200]
            and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False]
            and [q["label"] for q in t["requests"]] == ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"],
            "literal four requests and redirect authorization " + str(i))
        require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,
            "http_requests":4,"http_seconds":20,"maximum_chunks":256,"members":16,"metadata_bytes":1048576,
            "signed_redirects":1,"tar_bytes":16777216,"wall_seconds":180}
            and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 16777216
            and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384
            and t["chunk_count"] == execution["chunk_count"], "unchanged transport resource bounds " + str(i))
        require(t["output_transport"] == {"algorithm":"zlib","kind":"BOUNDED_ZLIB_GIT","level":9,
            "maximum_decoded_bytes":p["object"]["bytes"] + 1,"maximum_payload_bytes":4194304,"wbits":15}
            and t["compressed_roundtrip_verified"] is True and t["compressed_payload"] == p["transport"]["payload"]
            and t["descriptor"] == pins["descriptor"], "exact compressed object identity " + str(i))
        require(descriptor == {"schema":"p196-exact-zlib-object-carrier-v1","algorithm":"zlib",
            "byte_verification":"ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED","object":p["object"],
            "compressed":p["transport"]["payload"],"original_full_PASS_receipt":CACHE_EVIDENCE_PINS[names[i]],
            "Root_adoption":CACHE_EVIDENCE_PINS["Root_adoption"],"original_path":t["extracted_member"],
            "payload_path":"object/" + p["object"]["git_blob"] + ".olean.zlib"}, "complete exact descriptor " + str(i))
        require(reconstruction["schema"] == "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "BOUNDED_ZLIB_GIT" and reconstruction["run"] == execution["run"]
            and reconstruction["job"] == execution["job"] and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"] and reconstruction["compressed_payload"] == p["transport"]["payload"]
            and reconstruction["descriptor"] == pins["descriptor"] and reconstruction["receipt"] == pins["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == CACHE_EVIDENCE_PINS[names[i]]
            and reconstruction["root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"],
            "complete Root reconstruction provenance " + str(i))
        require(reconstruction["all_compressed_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["raw_git_availability_asserted"] is False
            and reconstruction["no_new_mathematical_credit"] is True
            and reconstruction["raw_decompression_roundtrip"] ==
                "Verified by the original transport; copied-provider gate must repeat bounded raw length/hash/eof checks",
            "historical reconstruction pending flag remains literal " + str(i))
        require(len(chunks) == execution["chunk_count"] and reconstruction["frames"] == execution["frames"]
            and all(q["index"] == j + 1 and q["offset"] == j * 16384
                and q["bytes"] == min(16384, p["transport"]["payload"]["bytes"] - j * 16384)
                and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None for j, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["transport"]["payload"]["bytes"],
            "all exact compressed chunk boundaries " + str(i))
        require(ph["schema"] == "P196_EXACT_ZLIB_ORIGINAL_OBJECT_PHYSICAL_READBACK_V1"
            and ph["status"] == "COMPLETE_SUPPORTED_BASE64_FILE_READBACK_VERIFIED"
            and ph["module"] == p["module"] and ph["source"] == p["source"] and ph["object"] == p["object"]
            and ph["compressed_payload"] == p["transport"]["payload"] and ph["descriptor"] == pins["descriptor"]
            and ph["transport_receipt"] == pins["transport"] and ph["root_reconstruction"] == pins["reconstruction"]
            and ph["original_receipt"] == CACHE_EVIDENCE_PINS[names[i]]
            and ph["root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"]
            and ph["readback_arguments"] == {"repository_full_name":REPO,"path":execution["payload_path"],
                "ref":execution["payload_commit"],"encoding":"base64"}
            and ph["response_metadata"] == {"sha":p["transport"]["payload"]["git_blob"],"encoding":"base64",
                "git_lfs_pointer":False,"base64_characters":4 * ((p["transport"]["payload"]["bytes"] + 2) // 3)}
            and ph["base64_full_response_received"] is True
            and ph["complete_decoded_payload_identities_checked"] is True
            and ph["mathematical_credit"] == "Original accepted receipt/adoption only" and ph["native_replays"] == 0,
            "Root completed supported physical readback, separate from pending reconstruction " + str(i))
        require(execution["payload_path"].endswith("/" + descriptor["payload_path"])
            and p["transport"] == {"kind":"BOUNDED_ZLIB_GIT","descriptor":pins["descriptor"],
                "payload":t["compressed_payload"],"maximum_decoded_bytes":p["object"]["bytes"] + 1},
            "exact immutable payload route and decoding bound " + str(i))
        # The compact physical record contains Root's full-readback result, not a copied payload.
        # This native gate rechecks every immutable compressed and uncompressed byte itself.
        compressed = blob(p["transport"]["payload"]["git_blob"])
        checked(compressed, p["transport"]["payload"], "Current exact cache compressed payload")
        for q in chunks:
            require(hashlib.sha256(compressed[q["offset"]:q["offset"] + q["bytes"]]).hexdigest() == q["sha256"],
                "exact original transport chunk " + str(i))
        decoder = zlib.decompressobj()
        raw = decoder.decompress(compressed, p["transport"]["maximum_decoded_bytes"])
        require(len(raw) == p["object"]["bytes"] and decoder.eof
            and not decoder.unused_data and not decoder.unconsumed_tail,
            "bounded raw length/eof/trailing-data guard " + str(i))
        checked(raw, p["object"], "Same original accepted cache object")
        results.append(d)
    CACHE_PHYSICAL_VALIDATED = True
    return results

