"""Exact current-source and reviewed-snapshot contracts for the fixed seven-module gate."""
import re

STANDARD = "p196-independent-source-api-review-v1"
OLDEST = "p196-root95-oldest-forward-r1-genuine-review-v1"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def ordered(value, endpoints, label):
    if isinstance(value, dict):
        require(set(value) == set(endpoints), label + " endpoint keys")
        return [value[name] for name in endpoints]
    require(isinstance(value, list) and len(value) == len(endpoints), label + " ordered size")
    return value

def origin(reviewed, target, role):
    expected_commit = target[role + "_origin_commit"]
    aliases = ("source_origin_commit", "source_snapshot", "source_origin") if role == "source" else (
        "audit_origin_commit", "audit_snapshot", "audit_origin")
    values = [reviewed[key] for key in aliases if key in reviewed]
    entry = reviewed[role]
    if "commit" in entry:
        values.append(entry["commit"])
    require(values and all(value == expected_commit for value in values), role + " exact origin aliases")
    require(entry["path"] == target[role + "_origin_path"] and
        entry["bytes"] == target[role + "_bytes"] and entry["sha256"] == target[role + "_sha256"], role + " complete file identity")
    blobs = [entry[key] for key in ("git_blob", "git_blob_sha1") if key in entry]
    require(blobs and all(value == target[role + "_git_blob"] for value in blobs), role + " all declared Git aliases")

def extract_types(target, body, audit):
    public = {}
    for match in re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)\b", body):
        name = target["module"] + "." + match.group(1)
        require(name not in public, "Duplicate public theorem")
        end = body.index(":=", match.end())
        public[name] = body[match.end():end]
    examples = list(re.finditer(r"(?m)^example\b", audit))
    require(len(examples) == len(target["endpoints"]), "Exact full imported examples")
    expanded = {}
    for name, match in zip(target["endpoints"], examples):
        end = audit.index(":=", match.end())
        expanded[name] = audit[match.end():end]
    require(set(public) == set(target["endpoints"]), "No missing or additional public endpoint")
    require({name: value.strip() for name, value in public.items()} ==
        {name: value.strip() for name, value in expanded.items()}, "Complete current source/imported type equality")
    return public, expanded

def validate(reviewed, target, body, audit, schemas):
    module, endpoints = target["module"], target["endpoints"]
    require(schemas["schema"] == "p196-next-seven-source-review-schema-allowlist-v1", "Current schema allowlist")
    require(schemas["allowed"] == [STANDARD, OLDEST] and
        reviewed["schema"] == target["source_review_schema"] == schemas["per_module"][module], "Exact selected schema")
    representation = target["source_review_representation"]
    require(schemas["representation_per_module"][module] == representation, "Selected type representation")
    require(reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING" and reviewed["checks_failed"] == 0 and
        reviewed["native_acceptance"] is False, "Genuine source status")
    require(reviewed["module"] == module and reviewed["endpoints"] == endpoints, "Exact reviewed module/endpoints")
    expected_snapshot = schemas["reviewed_snapshot_commit_per_module"][module]
    require(expected_snapshot == target["review_snapshot_commit"], "Selected reviewed-snapshot binding")
    if expected_snapshot is None:
        require(reviewed["schema"] == OLDEST and "reviewed_commit" not in reviewed, "Exact absent custom snapshot")
    else:
        require(reviewed.get("reviewed_commit") == expected_snapshot, "Exact declared reviewed snapshot")
    for role in ("source", "audit"):
        origin(reviewed, target, role)
    public, expanded = extract_types(target, body, audit)
    raw_public = [public[name] for name in endpoints]
    raw_expanded = [expanded[name] for name in endpoints]
    trimmed_public = [value.strip() for value in raw_public]
    trimmed_expanded = [value.strip() for value in raw_expanded]
    require(trimmed_public == trimmed_expanded, "Full current types")
    if reviewed["schema"] == STANDARD:
        require(reviewed["blockers"] == [] and reviewed["reviewed_commit"] == target["review_snapshot_commit"] and
            reviewed["full_expanded_audit_matches_public_type_byte_for_byte"] is True, "Standard genuine contract")
        if representation == "standard-endpoint-maps-trimmed":
            require(isinstance(reviewed["full_public_types"], dict) and isinstance(reviewed["full_expanded_types"], dict), "Explicit endpoint-map representation")
            require(ordered(reviewed["full_public_types"], endpoints, "public") == trimmed_public and
                ordered(reviewed["full_expanded_types"], endpoints, "audit") == trimmed_expanded, "All trimmed full types")
        elif representation == "standard-ordered-arrays-raw":
            require(module == "P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection" and
                target["source_origin_commit"] == "81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b", "Exact current v0 representation")
            require(isinstance(reviewed["full_public_types"], list) and isinstance(reviewed["full_expanded_types"], list), "Explicit ordered raw representation")
            require(reviewed["full_public_types"] == raw_public and reviewed["full_expanded_types"] == raw_expanded, "All ordered raw full types")
            require(reviewed["original_proof_source_commit"] == "eddb3b8dfcc7004a0b9c8c253ab1491905cf2479", "Preserved original proof authority")
        else:
            raise RuntimeError("Unselected standard representation")
    else:
        require(representation == "root95-ordered-raw-arrays" and
            module == "P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestForwardFourthProfile" and
            reviewed["source_origin"] == "022d85857048f262d44f2b8a0b7b8725d32cbab0" and
            reviewed["audit_origin"] == "ad5db125199cc76cdb6b39a98677882a50ea2f46", "Exact custom current report")
        require(reviewed["raw_public_types"] == raw_public and reviewed["raw_expanded_types"] == raw_expanded, "Custom complete raw type contract")
        require(reviewed["full_type_count"] == 1 and reviewed["checks_passed"] == 100 and
            reviewed["original_requests"] == reviewed["accepted_replays"] == 0, "Custom independent source review boundary")
    for key, expected in (("raw_public_types", raw_public), ("raw_expanded_types", raw_expanded)):
        if key in reviewed:
            require(ordered(reviewed[key], endpoints, key) == expected, "All declared raw type aliases")
    imported_form = schemas["explicit_imported_types_representation_per_module"][module]
    if imported_form == "exact-count":
        require(type(reviewed["explicit_imported_types"]) is int and
            reviewed["explicit_imported_types"] == len(endpoints), "Exact imported-type count")
    elif imported_form == "true-flag-with-explicit-full-count":
        require(reviewed["explicit_imported_types"] is True and
            type(reviewed["full_type_count"]) is int and reviewed["full_type_count"] == len(endpoints), "Imported-type flag with exact full count")
    else:
        require(imported_form == "absent-with-full-type-count" and reviewed["schema"] == OLDEST and
            "explicit_imported_types" not in reviewed, "Exact custom imported-type representation")
    for key in ("full_type_count", "full_endpoint_count"):
        if key in reviewed:
            require(type(reviewed[key]) is int and reviewed[key] == len(endpoints), "Declared full endpoint count")
    if "explicit_argument_counts" in reviewed:
        values = ordered(reviewed["explicit_argument_counts"], endpoints, "explicit argument counts")
        require(values == [target["explicit_argument_counts"][name] for name in endpoints], "Exact declared caller counts")
    if "argument_order" in reviewed:
        values = ordered(reviewed["argument_order"], endpoints, "argument order")
        expected = [target["argument_order"][name] for name in endpoints]
        require(all((value.split() if isinstance(value, str) else value) == wanted
            for value, wanted in zip(values, expected)), "Exact declared caller vectors")
    return {"module": module, "endpoints": endpoints, "schema": reviewed["schema"],
        "representation": representation, "full_public_types": dict(zip(endpoints, trimmed_public)),
        "full_expanded_types": dict(zip(endpoints, trimmed_expanded)), "native_acceptance": False}
