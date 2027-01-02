"""Pure validation of a separately selected, native-measured origin insertion.

This module performs no file, Git, network, process, or repository operation.
The public CLI authenticates every module and input before calling prepare().
An external Root selection is necessary; this module never creates one.
"""
import copy
import hashlib
import json
import re

SCHEMA = "p196.public-map.measured-historical-origin-selection.v1"
STATUS = "ROOT_SELECTED_NATIVE_MEASURED_HISTORICAL_ORIGINS"
MAX_BYTES = 100663296
DRIVER_PIN = {'bytes': 39609, 'git_blob': '37d8c6152a17829d2e8bea39fbb3f46e60fb862c', 'sha256': 'a54fdac5dabf5b44ee92890aa8239aef6e59c8289efe4898abda1d67f4162a87'}
TESTS_PIN = {'bytes': 22473, 'git_blob': '3b67d081ecaafa4496ddb0e07bb51f244654b921', 'sha256': '2072ca7ee405a5265c26876a6e1cbef4634fca160e81b8b05230c74e38b46c29'}
HELPER_PIN = {"bytes": 24571, "git_blob": "e620f910e6b40b2dc10b5e4507c00b96f15b205b", "sha256": "7500273c994d388b86a5f6662876b8f1449e97e7c5fe00036426ee1253683e09"}
BASE_ROLES = frozenset(("contract", "root_binding", "plan", "journal", "events",
                        "receipt", "table", "insertion", "inverse", "request"))

LIMITS = {'address_space_bytes': 8589934592, 'stack_bytes': 67108864, 'cpu_cores': 1, 'prepare_wall_seconds': 600, 'acquire_wall_seconds': 1800, 'derive_wall_seconds': 1800, 'command_wall_seconds': 300, 'cleanup_seconds': 30, 'command_output_bytes': 67108864, 'fetch_output_bytes': 8388608, 'maximum_original_commits': 4096, 'maximum_selected_payload_bytes': 17179869184, 'maximum_single_payload_bytes': 134217728, 'maximum_table_bytes': 268435456, 'maximum_candidate_bytes': 324608306, 'job_timeout_minutes': 120}
ACQUISITION = {'origin_urls': ['https://github.com/taco-jpg/p196-algorithm', 'https://github.com/taco-jpg/p196-algorithm.git'], 'commit_domain': 'Sorted exact union of request commits and normalized frozen singular-origin commits, measured from the pinned inputs before any fetch.', 'batch_commits': 16, 'filter': 'blob:none', 'depth': 1, 'tags': False, 'write_fetch_head': False, 'recurse_submodules': False, 'automatic_retry': False, 'persist_credentials': False, 'credential_environment': 'P196_ORIGIN_GIT_READ_TOKEN'}
OFFLINE = {'new_network_namespace_required': True, 'interfaces_exact': ['lo'], 'no_lazy_fetch': True, 'no_replace_objects': True, 'external_git_protocols_disabled': True, 'token_absent': True}
MAINTAINED_PATHS = frozenset(('tools/historical_origins.py', 'tools/test_historical_origins.py', 'tools/physical_migration.py', 'tools/checkpoint_history.py', 'tools/checkpoint_migration.py', 'tools/reference_audit_support.py'))


def need(value, message):
    if not value:
        raise ValueError(message)


def identity(raw):
    need(type(raw) is bytes, "Whole bytes required")
    return {"bytes": len(raw), "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest()}


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def parsed(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    def finite(value):
        raise ValueError("Nonfinite JSON value")
    need(type(raw) is bytes and len(raw) <= MAX_BYTES, "Bounded complete input")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=finite)


def pin(value):
    need(type(value) is dict and set(value) == {"bytes", "git_blob", "sha256"}, "Exact whole identity fields")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= 2147483648, "Exact identity byte count")
    for field, length in (("git_blob", 40), ("sha256", 64)):
        need(type(value[field]) is str and re.fullmatch("[a-f0-9]{" + str(length) + "}", value[field]), "Exact identity digest")
    return value


def name(value):
    need(type(value) is str and value and not value.startswith("/") and "\\" not in value
         and all(p not in ("", ".", "..", ".git") for p in value.split("/"))
         and not any(ord(c) < 32 or ord(c) == 127 for c in value), "Safe relative selected input")
    return value


def source(value):
    need(type(value) is dict and set(value) == {"commit", "tree", "files"}, "Exact selected source descriptor")
    need(type(value["files"]) is int and value["files"] > 0, "Exact selected source count")
    for field in ("commit", "tree"):
        need(type(value[field]) is str and re.fullmatch("[a-f0-9]{40}", value[field]), "Exact source identity")
    return value


def tuple_for(row, *, source_row=False):
    return (row["source_blob" if source_row else "blob"],
            row["source_mode" if source_row else "mode"], row["bytes"])


def complete_domain(request, legacy, helper):
    need(type(request) is dict and request.get("schema") == "p196.historical-origin-requests.v1"
         and request.get("operative_historical_origins") is None, "Exact unmeasured request source")
    rows = request.get("historical_origin_requests")
    need(type(rows) is list, "Complete historical request rows")
    prior = helper.HistoricalOrigins({"new_files": legacy}).rows()
    canonical, qualified, requested = {}, {}, set()
    request_commits, legacy_commits = set(), set()
    def add(row, original):
        path = row["path"]
        wanted = tuple_for(row)
        need(path not in canonical or canonical[path] == wanted, "Conflicting canonical tuple")
        canonical[path] = wanted
        for origin in row["origins"]:
            key = (origin["source_commit"], origin["source_path"])
            value = (path, *wanted)
            need(key not in qualified or qualified[key] == value, "Conflicting qualified origin")
            qualified[key] = value
            (request_commits if original else legacy_commits).add(origin["source_commit"])
    for row in prior:
        add(row, False)
    origin_count = byte_count = 0
    for item in rows:
        row = helper._row(item, request=True)
        need(row["path"] not in requested, "Duplicate request destination")
        requested.add(row["path"])
        origin_count += len(row["origins"])
        byte_count += row["bytes"]
        add(row, True)
    commits = sorted(request_commits | legacy_commits)
    canonical_rows = [{"path": path, "git_blob": t[0], "mode": t[1], "bytes": t[2]}
                      for path, t in sorted(canonical.items())]
    qualified_rows = [{"source_commit": k[0], "source_path": k[1], "canonical_path": v[0],
                       "git_blob": v[1], "mode": v[2], "bytes": v[3]}
                      for k, v in sorted(qualified.items())]
    counts = {"request_paths": len(requested), "request_origins": origin_count,
              "request_bytes": byte_count, "legacy_paths": len(prior),
              "legacy_origins": sum(len(r["origins"]) for r in prior),
              "selected_paths": len(canonical), "selected_origins": len(qualified),
              "selected_bytes": sum(t[2] for t in canonical.values()), "original_commits": len(commits)}
    return {"commits": commits, "request_commits": sorted(request_commits), "legacy_commits": sorted(legacy_commits),
            "canonical_expected_tuples": canonical_rows, "qualified_tuple_index": identity(encoded(qualified_rows)), "counts": counts}, prior


def fetch_command(commits):
    return ["git", "--no-replace-objects", "--no-lazy-fetch", "--no-optional-locks",
            "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no",
            "--depth=1", "--filter=blob:none", "--", "origin", *commits]


def validate_journal(journal, plan, plan_pin, bodies):
    need(type(journal) is dict and journal.get("schema") == "p196.native-historical-origin-fetch-journal.v1"
         and journal.get("plan") == plan_pin and journal.get("complete") is True, "Complete selected native journal")
    commits = plan["domain"]["commits"]
    records = journal.get("records")
    need(type(records) is list and len(records) == (len(commits) + 15) // 16
         and journal.get("commits") == commits, "Complete finite acquisition domain")
    expected_events, required, total = [], set(BASE_ROLES), 0
    for index, row in enumerate(records):
        batch = commits[index * 16:(index + 1) * 16]
        need(type(row) is dict and set(row) == {"ordinal", "commits", "command", "returncode", "stdout", "stderr"}
             and type(row["ordinal"]) is int and row["ordinal"] == index
             and row["commits"] == batch and row["command"] == fetch_command(batch)
             and type(row["returncode"]) is int and row["returncode"] == 0, "Exact successful acquisition record")
        for label in ("stdout", "stderr"):
            role = "fetch-%03d.%s.log" % (index, label)
            required.add(role)
            need(role in bodies and len(bodies[role]) <= 8388608
                 and identity(bodies[role]) == pin(row[label]), "Whole original acquisition diagnostic")
            total += len(bodies[role])
        expected_events.extend([{"ordinal": index, "state": "INTENT", "commits": batch},
                                {"ordinal": index, "state": "RETURNED", "record": row}])
    need(set(bodies) == required, "No omitted or extra native input roles")
    need(identity(bodies["events"]) == pin(journal["events"])
         and [parsed(line) for line in bodies["events"].splitlines()] == expected_events,
         "Complete native intent/result journal")
    need(type(journal["diagnostic_bytes"]) is int and journal["diagnostic_bytes"] == total <= 67108864,
         "Complete bounded acquisition diagnostics")
    observations = [identity("".join(c + " commit\n" for c in commits[i:i + 128]).encode())
                    for i in range(0, len(commits), 128)]
    need(journal.get("local_commit_observations") == observations, "All exact local commit observations")
    for stem, key in (("source", "source"), ("ci", "ci"), ("inputs", "inputs")):
        need(journal.get(stem + "_before") == journal.get(stem + "_after") == plan[key], "Unchanged acquisition inputs")
    need(journal.get("fetch_head_before") == journal.get("fetch_head_after")
         and journal.get("refs_changed") is False and journal.get("credential_persistence") is False
         and type(journal.get("original_Actions_requests")) is int and journal["original_Actions_requests"] == 0,
         "No acquisition authority expansion")
    before, after = journal.get("configuration_names_before"), journal.get("configuration_names_after")
    need(type(before) is list and type(after) is list and all(type(n) is str for n in before + after), "Complete local configuration names")
    need(set(before) <= set(after) and set(after) - set(before) <= {
        "remote.origin.promisor", "remote.origin.partialclonefilter", "extensions.partialclone"}, "Only original filtered-fetch configuration additions")
    for item in after:
        lower = item.lower()
        need("extraheader" not in lower and not lower.startswith(("credential.", "url.", "include.", "includeif."))
             and not lower.endswith(".proxy") and lower not in ("core.sshcommand", "core.fsmonitor", "core.hookspath"),
             "No persisted acquisition credential or command redirection")
    return observations


def parts_identity(parts):
    size = sum(len(part) for part in parts)
    sha, git = hashlib.sha256(), hashlib.sha1()
    git.update(b"blob " + str(size).encode() + b"\0")
    for part in parts:
        sha.update(part)
        git.update(part)
    return {"bytes": size, "git_blob": git.hexdigest(), "sha256": sha.hexdigest()}


def prepare(raw, current, context, selection, bodies, B, L, helper):
    """Authenticate the measured bundle and return one exact additive splice."""
    need(type(selection) is dict and set(selection) == {
        "schema", "selection_status", "Root_review", "producer_driver", "producer_tests",
        "helper", "source", "map_before", "inputs"}, "Exact measured-origin selection fields")
    need(selection["schema"] == SCHEMA and selection["selection_status"] == STATUS,
         "Separately selected native measurement required")
    need(pin(selection["Root_review"])["bytes"] > 0, "Nonempty separately supplied Root review")
    need(selection["producer_driver"] == DRIVER_PIN and selection["producer_tests"] == TESTS_PIN
         and selection["helper"] == HELPER_PIN, "Exact reviewed producer and adopted reader")
    selected_source = source(selection["source"])
    need(selected_source["commit"] == context.get("target_commit") and selected_source["files"] == len(current),
         "Native measurement belongs to this complete current source")
    need(type(raw) is bytes and len(raw) <= MAX_BYTES and identity(raw) == pin(selection["map_before"])
         == context.get("map_before"), "Unchanged literal context.map_before")
    need(type(bodies) is dict and type(selection["inputs"]) is dict
         and set(bodies) == set(selection["inputs"]) and BASE_ROLES <= set(bodies), "Exact selected whole input role map")
    files = set()
    for role, descriptor in selection["inputs"].items():
        need(role in BASE_ROLES or re.fullmatch(r"fetch-[0-9]{3}\.(stdout|stderr)\.log", role), "Selected input role")
        need(type(descriptor) is dict and set(descriptor) == {"file", "identity"}, "Exact selected input descriptor")
        path = name(descriptor["file"])
        need(path not in files, "Each whole selected role has its own path")
        files.add(path)
        need(type(bodies[role]) is bytes and len(bodies[role]) <= MAX_BYTES
             and identity(bodies[role]) == pin(descriptor["identity"]), "Whole selected input identity: " + role)
    objects = {role: parsed(bodies[role]) for role in BASE_ROLES - {"events", "insertion"}}
    contract, root, plan, journal, receipt = (objects[k] for k in ("contract", "root_binding", "plan", "journal", "receipt"))
    request, rows, inverse = (objects[k] for k in ("request", "table", "inverse"))
    need(type(contract) is dict and contract.get("schema") == "p196.native-historical-origin-derivation-contract.v1"
         and contract.get("repository") == "taco-jpg/p196-algorithm" and contract.get("root_selection") is None,
         "Selected inert native contract")
    need(contract["canonical_source"] == selected_source and contract["limits"] == LIMITS
         and contract["acquisition"] == ACQUISITION and contract["offline_measurement"] == OFFLINE,
         "Unchanged native acquisition, resource and offline boundary")
    for field in ("source_mutations", "manifest_adoption", "final39_acceptance", "native_Lean_acceptance"):
        need(contract.get(field) is False, "No producer authority expansion")
    need(type(contract.get("original_Actions_requests")) is int and contract["original_Actions_requests"] == 0,
         "No original Actions acquisition")
    need(type(root) is dict and set(root) == {
        "schema", "contract", "driver", "tests", "canonical_source", "expected_ci_parents", "expected_branch",
        "expected_run_number", "expected_attempt", "root_review", "allow_finite_commit_acquisition",
        "allow_offline_derivation", "source_mutations", "manifest_adoption"}, "Exact original native Root binding")
    need(root["schema"] == "p196.native-historical-origin-derivation-root.v1"
         and root["contract"] == identity(bodies["contract"]) and root["driver"] == DRIVER_PIN
         and root["tests"] == TESTS_PIN and root["canonical_source"] == selected_source
         and pin(root["root_review"])["bytes"] > 0, "Whole original producer selection")
    need(root["expected_branch"] == "organization/synthetic-migration-fixtures-01"
         and type(root["expected_run_number"]) is int and root["expected_run_number"] >= 1
         and type(root["expected_attempt"]) is int and root["expected_attempt"] == 1,
         "Exact original native run domain")
    need(type(root["expected_ci_parents"]) is list and 1 <= len(root["expected_ci_parents"]) <= 2
         and all(type(c) is str and re.fullmatch("[a-f0-9]{40}", c) for c in root["expected_ci_parents"]),
         "Original selected CI parents")
    need(root["allow_finite_commit_acquisition"] is True and root["allow_offline_derivation"] is True
         and root["source_mutations"] is False and root["manifest_adoption"] is False,
         "Original bounded native authorization")
    maintained = contract["maintained_sources"]
    need(type(maintained) is dict and set(maintained) == MAINTAINED_PATHS, "Exact six maintained native sources")
    need({k: maintained["tools/historical_origins.py"][k] for k in HELPER_PIN} == HELPER_PIN,
         "Literal adopted origin reader")
    input_rows = [contract["manifest_before"], contract["request"], *maintained.values()]
    expected_inputs = {}
    for row in input_rows:
        need(type(row) is dict and set(row) == {"path", "mode", "bytes", "git_blob", "sha256"}, "Exact producer source input tuple")
        path = name(row["path"])
        need(path not in expected_inputs and row["mode"] in ("100644", "100755"), "Unique ordinary producer source input")
        measured = pin({k: row[k] for k in ("bytes", "git_blob", "sha256")})
        need(current.get(path) == {"type": "blob", "mode": row["mode"], "bytes": row["bytes"], "git_blob": row["git_blob"]},
             "Producer input remains the same current tracked tuple")
        expected_inputs[path] = {"mode": row["mode"], **measured}
    need(contract["manifest_before"]["path"] == "docs/history/physical_migration.json"
         and {k: contract["manifest_before"][k] for k in ("bytes", "git_blob", "sha256")} == identity(raw),
         "Original manifest producer input")
    need({k: contract["request"][k] for k in ("bytes", "git_blob", "sha256")} == identity(bodies["request"]),
         "Whole exact request body")
    legacy, fields = [], set()
    for event in B.events(raw):
        if event[0] == "value":
            need(event[1] != "historical_origins", "No prior many-origin field or repeated insertion")
            fields.add(event[1])
        elif event[:2] == ("row", "new_files"):
            legacy.append(event[3])
    need({"schema_version", "base_commit"} <= fields, "Complete original map top-level values")
    domain, old_rows = complete_domain(request, legacy, helper)
    counts, wanted = domain["counts"], contract["request_domain"]
    need(type(wanted) is dict and all(type(value) is int and value >= 0 for value in wanted.values()),
         "Exact integer native request population")
    need(wanted == {"canonical_payloads": counts["request_paths"], "qualified_origins": counts["request_origins"],
                    "source_occurrences": request["counts"]["source_occurrences"],
                    "duplicate_qualified_occurrences": request["counts"]["duplicate_qualified_occurrences"],
                    "source_commits": len(domain["request_commits"]), "canonical_bytes": counts["request_bytes"]},
         "Complete declared native request population")
    need(type(wanted["source_occurrences"]) is int and type(wanted["duplicate_qualified_occurrences"]) is int
         and wanted["duplicate_qualified_occurrences"] >= 0
         and wanted["source_occurrences"] == wanted["qualified_origins"] + wanted["duplicate_qualified_occurrences"],
         "Exact preserved occurrence accounting")
    need(counts["original_commits"] <= LIMITS["maximum_original_commits"]
         and counts["selected_bytes"] <= LIMITS["maximum_selected_payload_bytes"]
         and all(r["bytes"] <= LIMITS["maximum_single_payload_bytes"] for r in domain["canonical_expected_tuples"]),
         "Original finite measurement bounds")
    need(type(plan) is dict and set(plan) == {"schema", "contract", "root_binding", "source", "ci", "inputs", "domain",
        "original_Actions_requests", "source_mutations", "payload_digests_measured", "acquisition_environment"}, "Complete original native plan")
    need(plan["schema"] == "p196.native-historical-origin-derivation-plan.v1"
         and plan["contract"] == identity(bodies["contract"]) and plan["root_binding"] == identity(bodies["root_binding"])
         and plan["domain"] == domain and plan["inputs"] == expected_inputs
         and type(plan["original_Actions_requests"]) is int and plan["original_Actions_requests"] == 0
         and plan["source_mutations"] is False and plan["payload_digests_measured"] is False,
         "Recomputed complete native finite plan")
    empty = identity(b"")
    for state, is_source in ((plan["source"], True), (plan["ci"], False)):
        need(type(state) is dict and set(state) == ({"commit", "tree", "status", "refs", "files", "tracked_tree_records"}
             if is_source else {"commit", "tree", "status", "refs"}), "Exact original native checkout observation")
        need(all(type(state[k]) is str and re.fullmatch("[a-f0-9]{40}", state[k]) for k in ("commit", "tree"))
             and state["status"] == empty, "Clean exact original checkout")
        pin(state["refs"])
        if is_source:
            need({k: state[k] for k in selected_source} == selected_source, "Original measured checkout matches selected source")
            pin(state["tracked_tree_records"])
    observations = validate_journal(journal, plan, identity(bodies["plan"]), bodies)
    need(type(receipt) is dict and receipt.get("schema") == "p196.native-historical-origin-derivation-receipt.v1"
         and receipt.get("status") == "MEASURED_TABLE_AND_SEPARATE_CANDIDATE", "Completed native measurement receipt required")
    for role, key in (("contract", "contract"), ("root_binding", "root_binding"), ("plan", "plan"), ("journal", "fetch_journal")):
        need(receipt.get(key) == identity(bodies[role]), "Whole native receipt input binding")
    for stem in ("source", "ci", "inputs"):
        need(receipt.get(stem + "_before") == receipt.get(stem + "_after") == plan[stem], "Native before/after source invariance")
    need(type(receipt.get("original_commits")) is int and receipt["original_commits"] == len(domain["commits"])
         and receipt.get("local_commit_observations") == observations, "Complete local original object domain")
    for field in ("source_mutations", "manifest_adoption", "final39_acceptance", "native_Lean_acceptance", "semantic_origin_acceptance"):
        need(receipt.get(field) is False, "No inferred native or final publication acceptance")
    need(type(receipt.get("original_Actions_requests")) is int and receipt["original_Actions_requests"] == 0,
         "No new original Actions requests")
    resources, interpreter = receipt.get("resources"), receipt.get("python")
    need(type(resources) is dict and set(resources) == {"elapsed_seconds", "peak_rss_kib", "affinity", "address_space_limit", "stack_limit"}
         and type(resources["elapsed_seconds"]) in (int, float) and 0 <= resources["elapsed_seconds"] <= LIMITS["derive_wall_seconds"]
         and type(resources["peak_rss_kib"]) is int and 0 < resources["peak_rss_kib"] <= LIMITS["address_space_bytes"] // 1024
         and type(resources["affinity"]) is list and len(resources["affinity"]) == 1
         and type(resources["affinity"][0]) is int and resources["affinity"][0] >= 0
         and resources["address_space_limit"] == [LIMITS["address_space_bytes"]] * 2
         and resources["stack_limit"] == [LIMITS["stack_bytes"]] * 2, "Observed unchanged native resource limits")
    need(type(interpreter) is dict and set(interpreter) == {"executable", "resolved_executable", "version", "whole_binary"}
         and all(type(interpreter[k]) is str and interpreter[k] for k in ("executable", "resolved_executable", "version"))
         and pin(interpreter["whole_binary"])["bytes"] > 0, "Complete native interpreter measurement")
    need(type(receipt.get("invocation")) is list and len(receipt["invocation"]) > 1
         and all(type(arg) is str for arg in receipt["invocation"]) and receipt["invocation"][1] == "derive",
         "Original native derivation invocation")
    acquisition, offline = plan["acquisition_environment"], receipt.get("offline")
    need(type(acquisition) is dict and set(acquisition) == {"network_namespace", "uid", "gid", "source_owner"}
         and type(offline) is dict and set(offline) == {"network_namespace", "interfaces", "uid", "gid"}, "Whole offline boundary observation")
    need(all(type(acquisition[key]) is int for key in ("uid", "gid", "source_owner")), "Exact acquisition owner types")
    need(type(acquisition["network_namespace"]) is str and type(offline["network_namespace"]) is str
         and acquisition["network_namespace"] != offline["network_namespace"] and offline["interfaces"] == ["lo"]
         and type(offline["uid"]) is int and offline["uid"] > 0 and type(offline["gid"]) is int
         and offline["uid"] == acquisition["uid"] == acquisition["source_owner"]
         and offline["gid"] == acquisition["gid"], "Observed unprivileged loopback-only measurement")
    need(type(rows) is list and helper.HistoricalOrigins({"historical_origins": rows}).rows() == rows
         and encoded(rows) == bodies["table"], "Complete normalized native table bytes")
    measured_tuples, qualified, by_path = [], [], {row["path"]: row for row in rows}
    for row in rows:
        path = row["path"]
        need(current.get(path) == {"type": "blob", "mode": row["mode"], "git_blob": row["blob"], "bytes": row["bytes"]},
             "Every measured payload remains the same actual current tuple")
        measured_tuples.append({"path": path, "git_blob": row["blob"], "mode": row["mode"], "bytes": row["bytes"]})
        for origin in row["origins"]:
            qualified.append({"source_commit": origin["source_commit"], "source_path": origin["source_path"],
                              "canonical_path": path, "git_blob": origin["source_blob"], "mode": origin["source_mode"], "bytes": origin["bytes"]})
    qualified.sort(key=lambda item: (item["source_commit"], item["source_path"]))
    need(measured_tuples == domain["canonical_expected_tuples"]
         and identity(encoded(qualified)) == domain["qualified_tuple_index"], "Exact complete native origin domain")
    for old in old_rows:
        row = by_path[old["path"]]
        need(all(row[k] == old[k] for k in old if k != "origins")
             and all(origin in row["origins"] for origin in old["origins"]), "Every frozen singular origin retained literally")
    projection = {"canonical_paths": len(rows), "qualified_origins": len(qualified),
                  "canonical_bytes": sum(r["bytes"] for r in rows), "qualified_tuple_index": domain["qualified_tuple_index"],
                  "every_sha256_measured": True, "legacy_singular_fields_rewritten": False}
    need(receipt.get("projection") == projection, "Exact native measured digest projection")
    end = len(raw.rstrip())
    need(end > 0 and raw[end - 1:end] == b"}", "Complete original outer object")
    offset = end - 1
    while offset and raw[offset - 1:offset] in (b" ", b"\t", b"\r", b"\n"):
        offset -= 1
    inserted = b',\n  "historical_origins": ' + bodies["table"].rstrip(b"\n")
    need(bodies["insertion"] == inserted, "Exact one-field native insertion bytes")
    candidate_pin = parts_identity((raw[:offset], inserted, raw[offset:]))
    expected_inverse = {"schema": "p196.historical-origin-one-insertion-inverse.v1", "offset": offset,
                        "inserted": identity(inserted), "before": identity(raw), "after": candidate_pin,
                        "removed_before_bytes": 0, "other_before_bytes_changed": 0,
                        "inverse": "Require the complete afterimage and exact inserted bytes at offset, remove that one span, require the complete original before pin."}
    need(inverse == expected_inverse and all(type(inverse[key]) is int for key in
         ("offset", "removed_before_bytes", "other_before_bytes_changed")),
         "Complete native candidate insertion/inverse identity")
    expected_outputs = {"historical_origins.json": identity(bodies["table"]),
                        "historical_origins.insertion.bin": identity(inserted),
                        "physical_migration.candidate.json": candidate_pin,
                        "manifest_inverse.json": identity(bodies["inverse"])}
    need(receipt.get("outputs") == expected_outputs, "Whole native output correspondence")
    need(len(bodies["table"]) <= LIMITS["maximum_table_bytes"]
         and candidate_pin["bytes"] <= LIMITS["maximum_candidate_bytes"], "Native output execution bounds")
    scope = {"selection": L.ident(L.canonical(selection)), "Root_review": copy.deepcopy(selection["Root_review"]),
             "source": copy.deepcopy(selected_source), "table": identity(bodies["table"]), "inserted": identity(inserted),
             "native_receipt": identity(bodies["receipt"]), "native_inverse": identity(bodies["inverse"]),
             "native_plan": identity(bodies["plan"]), "native_journal": identity(bodies["journal"])}
    return {"schema": "p196.public-map.validated-historical-insertion.v1", "map_before": identity(raw),
            "offset": offset, "table": bodies["table"], "inserted": inserted, "rows": rows, "scope": scope,
            "validation": {"native_projection": projection, "legacy_paths": len(old_rows),
                           "original_commits": len(domain["commits"]), "native_candidate": candidate_pin,
                           "input_roles": len(bodies), "source_mutations": False, "native_Lean_acceptance": False}}
