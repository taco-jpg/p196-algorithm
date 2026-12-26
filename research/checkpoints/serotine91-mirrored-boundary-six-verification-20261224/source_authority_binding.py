"""Validate the six boundary source packets and their independent full15 reviews.

This module performs data checks only. The caller supplies exact bytes and the
unchanged source-policy and audit helpers; no process, network, or ref is touched.
"""
import hashlib
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pin(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def at(value, pointer):
    for key in pointer:
        value = value[key]
    return value


def expected_audit(row):
    require(row["audit_layout"] == "batched" and row["audit_query_order"] == "examples_then_queries",
            "The current full15 expanded audit layout is fixed")
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + "".join(
        "#print axioms " + name + "\n" for name in row["endpoints"])


def required_files(spec):
    names = {"SOURCE_AUTHORITIES.json"}
    for item in spec["modules"]:
        names.update((item["packet_file"], item["source_file"], item["audit_file"], item["metadata_file"]))
        names.update(review["file"] for review in item["reviews"])
    return names


def validate_sources(spec, payload, rows, source_origins, engine, policy):
    require(spec["schema"] == "p196-r91-mirrored-boundary-six-source-authorities-v1",
            "Exact source-authority schema required")
    require(spec["status"] == "EXACT_CURRENT_SOURCES_AND_FULL_AUDITS_WITH_INDEPENDENT_REVIEWS",
            "All current source authorities must be resolved")
    require(len(rows) == len(spec["modules"]) == 6
            and [row["module"] for row in rows] == spec["module_order"]
            and spec["endpoint_counts"] == [2, 3, 2, 3, 2, 3],
            "Exact six/full15 source inventory required")
    require(set(source_origins) == set(spec["module_order"]), "Source-origin membership differs")
    require(required_files(spec) <= set(payload), "A full source authority body is absent")
    require(json.loads(payload["SOURCE_AUTHORITIES.json"]) == spec,
            "Source-authority text and supplied data differ")
    require(engine.NATIVE_PROCESSES == 0, "Source validation cannot execute native")
    endpoints, bindings, distinct_reviews = [], [], set()
    for index, (item, row) in enumerate(zip(spec["modules"], rows)):
        name = row["module"]
        require(item["module"] == name and item["canonical_row"] == row,
                name + ": exact current metadata differs")
        require(row["source_origin"] == source_origins[name] and row["original_source_commit"] is None,
                name + ": source authority must be the actual immutable packet")
        packet_raw = payload[item["packet_file"]]
        source = payload[item["source_file"]]
        audit = payload[item["audit_file"]]
        metadata_raw = payload[item["metadata_file"]]
        for raw, key in ((packet_raw, "packet"), (source, "source"), (audit, "audit"), (metadata_raw, "metadata")):
            require(pin(raw) == item[key], name + ": exact " + key + " bytes differ")
        packet = json.loads(packet_raw)
        metadata = json.loads(metadata_raw)
        require(item["source_packet_body_pointers"] and item["audit_packet_body_pointers"],
                name + ": actual packet body pointers required")
        require(all(at(packet, pointer).encode("utf-8") == source
                    for pointer in item["source_packet_body_pointers"]),
                name + ": source is not the exact supplied packet body")
        require(all(at(packet, pointer).encode("utf-8") == audit
                    for pointer in item["audit_packet_body_pointers"]),
                name + ": audit is not the exact supplied packet body")
        require(metadata["module"] == name, name + ": original metadata module differs")
        if item["metadata_style"] == "full_contract":
            for key in ("imports", "endpoints", "audit_header", "type_examples", "audit_layout"):
                require(metadata[key] == row[key], name + ": complete metadata field differs: " + key)
        else:
            require(item["metadata_style"] == "endpoint_records",
                    name + ": unrecognized original metadata format")
            require(metadata["full_endpoints"] == spec["endpoint_counts"][index]
                    and [record["name"] for record in metadata["endpoints"]] == row["endpoints"]
                    and [record["type_example"] for record in metadata["endpoints"]] == row["type_examples"]
                    and [record["argument_count"] for record in metadata["endpoints"]] == item["argument_counts"],
                    name + ": literal original endpoint records differ")
            require(audit.decode("utf-8").split("example\n", 1)[0] == row["audit_header"]
                    and row["audit_layout"] == "batched",
                    name + ": original audit header/layout differs")
        require({key: metadata["source"][key] for key in ("bytes", "sha256", "git_blob")} == item["source"]
                and {key: metadata["audit"][key] for key in ("bytes", "sha256", "git_blob")} == item["audit"],
                name + ": original metadata source/audit identities differ")
        require(at(packet, item["metadata_packet_body_pointer"]).encode("utf-8") == metadata_raw,
                name + ": original metadata packet body differs")
        require(row["source_bytes"] == len(source) and row["source_sha256"] == pin(source)["sha256"]
                and row["audit_bytes"] == len(audit) and row["audit_sha256"] == pin(audit)["sha256"],
                name + ": current source/audit row pins differ")
        require(len(row["endpoints"]) == len(row["type_examples"]) == spec["endpoint_counts"][index],
                name + ": full endpoint count differs")
        require(audit.decode("utf-8") == expected_audit(row),
                name + ": literal complete expanded audit differs")
        engine.validate_source(source, policy, row["imports"])
        engine.validate_source(audit, policy, [name])
        require(sum(line == "example" or line.startswith("example ") or line.startswith("example:")
                    for line in policy.strip(audit.decode("utf-8")).splitlines()) == spec["endpoint_counts"][index],
                name + ": literal full intended-type examples required")
        current_source_bound = False
        current_audit_bound = False
        review_blobs = []
        for review_spec in item["reviews"]:
            review_raw = payload[review_spec["file"]]
            require(pin(review_raw) == review_spec["pin"], name + ": exact independent review bytes differ")
            review = json.loads(review_raw)
            require(at(review, review_spec["status_pointer"]) == review_spec["expected_status"],
                    name + ": current independent review verdict differs")
            for key, value in review_spec["identity_fields"].items():
                require(review[key] == value, name + ": independent reviewer/author identity differs")
            checks = at(review, review_spec["checks_pointer"])
            findings = at(review, review_spec["findings_pointer"])
            require(isinstance(checks, list) and len(checks) == review_spec["declared_check_count"],
                    name + ": independent review check count differs")
            require(isinstance(findings, list) and len(findings) == review_spec["declared_finding_count"],
                    name + ": independent review finding count differs")
            form = review_spec["checks_format"]
            if form["kind"] == "passing_check_name_strings":
                require(all(isinstance(value, str) and value for value in checks),
                        name + ": passing check-name list differs")
            else:
                require(form["kind"] == "result_field"
                        and all(value.get(form["field"]) == form["value"] for value in checks),
                        name + ": an independent review check did not pass")
            for pointer in review_spec["source_pin_pointers"]:
                require(at(review, pointer) == item["source"]["sha256"],
                        name + ": reviewed current source pin differs")
                current_source_bound = True
            for pointer in review_spec["audit_pin_pointers"]:
                require(at(review, pointer) == item["audit"]["sha256"],
                        name + ": reviewed current full audit pin differs")
                current_audit_bound = True
            review_blobs.append(review_spec["pin"]["git_blob"])
            distinct_reviews.add(review_spec["pin"]["git_blob"])
        require(current_source_bound and current_audit_bound,
                name + ": a genuine current source and full audit review is required")
        origin = source_origins[name]
        require(origin["packet_blob"] == item["packet"]["git_blob"]
                and origin["packet_bytes"] == item["packet"]["bytes"]
                and origin["packet_sha256"] == item["packet"]["sha256"]
                and origin["source_blob"] == item["source"]["git_blob"]
                and origin["audit_blob"] == item["audit"]["git_blob"]
                and origin["review_blobs"] == review_blobs,
                name + ": declared source/review origins differ")
        active = [review for review in item["reviews"] if review["source_pin_pointers"]][-1]
        require(origin["review_blob"] == active["pin"]["git_blob"]
                and origin["review_bytes"] == active["pin"]["bytes"]
                and origin["review_sha256"] == active["pin"]["sha256"],
                name + ": active current-source review differs")
        bindings.append({
            "module": name, "source": item["source"], "audit": item["audit"],
            "packet": item["packet"], "review_blobs": review_blobs,
            "full_endpoint_count": spec["endpoint_counts"][index],
        })
        endpoints.extend(row["endpoints"])
    require(len(endpoints) == len(set(endpoints)) == 15 and len(distinct_reviews) == 6,
            "Exact fifteen distinct endpoints and six independent review records required")
    require(engine.NATIVE_PROCESSES == 0, "Source validation executed native")
    return {
        "schema": "p196-r91-mirrored-boundary-six-source-review-binding-v1",
        "status": "ALL_6_CURRENT_SOURCES_15_FULL_AUDITS_AND_6_REVIEWS_VALIDATED_NO_NATIVE",
        "module_count": 6, "full_endpoint_count": 15,
        "independent_review_record_count": 6, "modules": bindings,
        "native_processes": 0, "dependency_compilations": 0, "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0,
    }
