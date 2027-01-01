"""Exact fixed177 historical manifest admission; no execution or current authority.

Six original bodies and seven validator roles are selected individually. The
unchanged historical migration builds complete original source views; this
adapter also accepts the same bytes at the one selected current path. Selection
dependencies remain local data and do not gain automatic manifest admission.
"""
from pathlib import Path
import audit_fixed_original_manifests as B
import audit_fixed99_ffba_manifests as F

DATA_FILE = "fixed177_manifest_bindings.json"
DATA_PIN = {"bytes":309938,"sha256":"9cd4e72b3c0a4fa702e337ed138d4018636bd69029d42006e96e26cafc15d616","git_blob":"bc91cee61aa9309b6647ba64708ac7925a784b93"}
DEPENDENCIES = {"audit_fixed_original_manifests.py":{"bytes":31784,"sha256":"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1","git_blob":"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7"},"audit_fixed99_ffba_manifests.py":{"bytes":42137,"sha256":"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd","git_blob":"00d6420b6fc98e18432d55119f73ce764c6273c9"}}
MAX_BODY = 1270677
MAX_TABLE = 540582
ROLE_BODIES = {
    "research/checkpoints/494839-original-guard29/history/PRE_APPROACH_JOIN_MANIFEST.json": "380c9251cc35534cf7596c5a522d68c0deb8d706",
    "research/checkpoints/494839-original-guard29/MANIFEST.json": "f1986f4ba46baed332a58e66022697c69449dff1",
    "research/checkpoints/494839-original-guard29/original/control_evidence/MANIFEST.json": "f1986f4ba46baed332a58e66022697c69449dff1",
    "research/checkpoints/494839-original-guard29/original/control_evidence/FRESH_CACHE_MANIFEST.json": "f198b1d7ca8ae0457eb6ab11185e094bcef32d07",
    "research/checkpoints/ffba-left-tail-verified52/root361-ready-supplier-and-raw-five-source-artifact-only/MANIFEST.json": "51b76eec620589fec8d0d4bce2baa3e177ee168d",
    "research/checkpoints/ffba-left-tail-verified52/root361-future-rows-fifteen-ten-continuation-artifact-only/MANIFEST.json": "caf2594efd3af139637d660d94ae95ac487dc0fe",
    "research/checkpoints/ffba-left-tail-verified52/root361-ready-supplier-and-raw-five-source-artifact-only/PREPARED_MANIFEST.json": "d10a69c58e8283a3a976ea6e20b93ac04b7422dd"
}
EXPECTED = {
    "380c9251cc35534cf7596c5a522d68c0deb8d706": {
        "identity": {
            "bytes": 143789,
            "sha256": "5cfd342c419045ecef1eb77b74ad212b493b95e530bd5bcdcd4214a51a620dab",
            "git_blob": "380c9251cc35534cf7596c5a522d68c0deb8d706"
        },
        "canonical_path": "research/automata/closed-safe-dfa/arithmetic-guard/physical-profile-successor/control-records/pre-approach-join-manifest--380c9251cc35.json",
        "original_roles": [
            "research/checkpoints/494839-original-guard29/history/PRE_APPROACH_JOIN_MANIFEST.json"
        ],
        "kind": "guard29-control",
        "schema": "P196_ORIGINAL_GUARD29_NATIVE_MANIFEST_V1"
    },
    "f1986f4ba46baed332a58e66022697c69449dff1": {
        "identity": {
            "bytes": 144021,
            "sha256": "0ccfca2e0ddc44feb27a0eb0beaeac035f9873df76f50c010ca652922cbc41f0",
            "git_blob": "f1986f4ba46baed332a58e66022697c69449dff1"
        },
        "canonical_path": "research/automata/closed-safe-dfa/arithmetic-guard/physical-profile-successor/control-records/manifest--f1986f4ba46b.json",
        "original_roles": [
            "research/checkpoints/494839-original-guard29/MANIFEST.json",
            "research/checkpoints/494839-original-guard29/original/control_evidence/MANIFEST.json"
        ],
        "kind": "guard29-control",
        "schema": "P196_ORIGINAL_GUARD29_NATIVE_MANIFEST_V1"
    },
    "f198b1d7ca8ae0457eb6ab11185e094bcef32d07": {
        "identity": {
            "bytes": 408493,
            "sha256": "5368d85802c65a2e9ace11e6880ad7b1d74cc05d5c2772f0c95e4f6da34e3034",
            "git_blob": "f198b1d7ca8ae0457eb6ab11185e094bcef32d07"
        },
        "canonical_path": "research/automata/closed-safe-dfa/arithmetic-guard/physical-profile-successor/control-records/fresh-cache-manifest--f198b1d7ca8a.json",
        "original_roles": [
            "research/checkpoints/494839-original-guard29/original/control_evidence/FRESH_CACHE_MANIFEST.json"
        ],
        "kind": "guard29-copy-cache",
        "schema": "P196_ORIGINAL_GUARD29_FRESH_CACHE_V1"
    },
    "51b76eec620589fec8d0d4bce2baa3e177ee168d": {
        "identity": {
            "bytes": 88162,
            "sha256": "5c1abecc8c946cf1bb44b7516a68232cdb0c44b6d5195df59ff61d69898b8537",
            "git_blob": "51b76eec620589fec8d0d4bce2baa3e177ee168d"
        },
        "canonical_path": "research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--51b76eec6205.json",
        "original_roles": [
            "research/checkpoints/ffba-left-tail-verified52/root361-ready-supplier-and-raw-five-source-artifact-only/MANIFEST.json"
        ],
        "kind": "ffba-planned-control",
        "schema": "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
    },
    "caf2594efd3af139637d660d94ae95ac487dc0fe": {
        "identity": {
            "bytes": 85311,
            "sha256": "b82ed11a71e91c3ded5866b3fa1afeed7eda6ec820fe82dcc84c6de5544f09ca",
            "git_blob": "caf2594efd3af139637d660d94ae95ac487dc0fe"
        },
        "canonical_path": "research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--caf2594efd3a.json",
        "original_roles": [
            "research/checkpoints/ffba-left-tail-verified52/root361-future-rows-fifteen-ten-continuation-artifact-only/MANIFEST.json"
        ],
        "kind": "ffba-planned-control",
        "schema": "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
    },
    "d10a69c58e8283a3a976ea6e20b93ac04b7422dd": {
        "identity": {
            "bytes": 87858,
            "sha256": "a29987aee32225b2f2fbee911ddd58cc8021e29af6ae76318bbc62a8aa68d0ca",
            "git_blob": "d10a69c58e8283a3a976ea6e20b93ac04b7422dd"
        },
        "canonical_path": "research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--d10a69c58e82.json",
        "original_roles": [
            "research/checkpoints/ffba-left-tail-verified52/root361-ready-supplier-and-raw-five-source-artifact-only/PREPARED_MANIFEST.json"
        ],
        "kind": "ffba-planned-control",
        "schema": "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
    }
}
NONAUTOMATIC = {
    "03b457d818b697b352abe4e8efe806cf4be265c4": "research/automata/closed-safe-dfa/arithmetic-guard/physical-profile-successor/control-records/pre-approach-join-selection--03b457d818b6.json",
    "20f315724b87edafa1ef7ce2eb120264e65fd44d": "research/orbit196/first-hit/terminal-carry/control-records/original-frozen-selection--20f315724b87.json",
    "25efd47adc7fcd51ac3b44c8aaece9a462b01426": "research/automata/closed-safe-dfa/arithmetic-guard/physical-profile-successor/control-records/selection--25efd47adc7f.json",
    "39fff0aea33ea950271c1073bdccb37eaff255e9": "research/orbit196/first-hit/terminal-carry/control-records/original-frozen-selection--39fff0aea33e.json",
    "ec2522eed0e120c631a3a7ec8cc3a25fded7fdd6": "research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--ec2522eed0e1.json"
}
EXCLUSIVE_SCHEMAS = {"P196_ORIGINAL_GUARD29_NATIVE_MANIFEST_V1",
                     "P196_ORIGINAL_GUARD29_FRESH_CACHE_V1"}
_TABLE = None

def exact_pin(value):
    B.need(type(value) is dict and set(value) == {"bytes", "git_blob", "sha256"}
           and type(value["bytes"]) is int and 0 <= value["bytes"] <= MAX_BODY
           and type(value["git_blob"]) is str and B.digest(value["git_blob"], 40)
           and type(value["sha256"]) is str and B.digest(value["sha256"], 64),
           "Exact bounded local identity")
    return value


def required_zero(value, keys, label):
    B.need(type(value) is dict, label)
    for key in keys:
        B.need(key in value and type(value[key]) is int and value[key] == 0,
               label + ": " + key)


def load_object(root, name, pin):
    exact_pin(pin)
    raw = B.read_regular(root, name, pin["bytes"])
    B.need(F.equal(B.identity(raw), pin), "Complete selected local bytes differ: " + name)
    value = F.strict(raw)
    B.need(type(value) is dict, "Historical JSON object required")
    F.scan(value)
    return value, raw


def validate_table(value):
    B.need(type(value) is dict and set(value) ==
           {"schema", "selection", "manifests", "nonautomatic", "qualification"}
           and value["schema"] == "p196.fixed177.historical-manifest-bindings.v1",
           "Exact fixed177 sidecar schema")
    selection = value["selection"]
    B.need(type(selection) is dict and type(selection["bodies"]) is int
           and selection["bodies"] == 6 and type(selection["original_roles"]) is int
           and selection["original_roles"] == 7
           and type(selection["nonautomatic_selection_bodies"]) is int
           and selection["nonautomatic_selection_bodies"] == 5
           and selection["candidate"] == "c2de167882f894305ee0e69495f0104b9927aead"
           and selection["tree"] == "b95b363a158804b183692f724899e91e4cf8aa64",
           "Exact finite selected body, role and actual membership domain")
    for key in ("original_locator", "actual_membership"):
        exact_pin(selection[key])
    rows = value["manifests"]
    B.need(type(rows) is list and len(rows) == 6, "Exactly six admitted historical bodies")
    result = {}
    for row in rows:
        B.need(type(row) is dict and set(row) == {
            "identity", "canonical_path", "original_roles", "schema", "recorded_status",
            "kind", "top_level_keys", "metadata_census", "expected", "dependencies",
            "historical_only"}, "Exact manifest-binding field domain")
        pin = exact_pin(row["identity"])
        blob = pin["git_blob"]
        B.need(blob in EXPECTED and blob not in result
               and F.equal({key: row[key] for key in EXPECTED[blob]}, EXPECTED[blob])
               and B.safe_path(row["canonical_path"])
               and row["historical_only"] is True, "Exact body, path, kind and original roles")
        B.need(type(row["top_level_keys"]) is list
               and row["top_level_keys"] == sorted(set(row["top_level_keys"]))
               and all(type(k) is str for k in row["top_level_keys"])
               and type(row["expected"]) is dict
               and type(row["dependencies"]) is list, "Typed complete field and dependency domains")
        census = row["metadata_census"]
        B.need(type(census) is dict and set(census) ==
               {"nodes", "maximum_depth", "complete_identities"}
               and all(F.integer(n) for n in census.values())
               and 1 <= census["nodes"] <= F.MAX_NODES
               and census["maximum_depth"] <= F.MAX_DEPTH, "Unchanged metadata traversal bounds")
        labels = set()
        for dep in row["dependencies"]:
            B.need(type(dep) is dict and set(dep) ==
                   {"label", "identity", "canonical_path", "schema", "original_paths"},
                   "Exact dependency binding")
            target = exact_pin(dep["identity"])["git_blob"]
            B.need(type(dep["label"]) is str and dep["label"] not in labels
                   and target in EXPECTED.keys() | NONAUTOMATIC.keys()
                   and dep["canonical_path"] ==
                   (EXPECTED[target]["canonical_path"] if target in EXPECTED else NONAUTOMATIC[target])
                   and type(dep["original_paths"]) is dict
                   and set(dep["original_paths"]) == set(row["original_roles"])
                   and all(B.safe_path(p) for p in dep["original_paths"].values()),
                   "Every dependency has one exact path in every admitted source view")
            labels.add(dep["label"])
        result[blob] = row
    B.need(set(result) == set(EXPECTED), "Complete six-body domain")
    nonauto = value["nonautomatic"]
    B.need(type(nonauto) is list and len(nonauto) == 5, "Five selections remain separate")
    seen = set()
    for row in nonauto:
        B.need(type(row) is dict and set(row) == {
            "identity", "canonical_path", "original_roles", "schema", "recorded_status",
            "treatment", "automatic_manifest_admission"}, "Exact nonautomatic declaration")
        blob = exact_pin(row["identity"])["git_blob"]
        B.need(blob in NONAUTOMATIC and blob not in seen
               and row["canonical_path"] == NONAUTOMATIC[blob]
               and row["automatic_manifest_admission"] is False
               and not set(row["original_roles"]).intersection(ROLE_BODIES)
               and row["treatment"] in {
                   "exact-local-selection-dependency-not-an-automatic-role",
                   "unchanged-structured-JSON-only"}, "Selections gain no automatic role")
        seen.add(blob)
    B.need(seen == set(NONAUTOMATIC), "Complete five-selection declaration")
    return result


def bindings():
    global _TABLE
    if _TABLE is None:
        base = Path(__file__).resolve().parent
        for name, pin in DEPENDENCIES.items():
            raw = B.read_regular(base, name, pin["bytes"])
            B.need(F.equal(B.identity(raw), pin), "Literal historical helper changed: " + name)
        raw = B.read_regular(base, DATA_FILE, MAX_TABLE)
        B.need(F.equal(B.identity(raw), DATA_PIN), "Whole fixed177 sidecar changed")
        _TABLE = validate_table(F.strict(raw))
    return _TABLE


def local_dependencies(root, name, role, binding):
    current = name == binding["canonical_path"]
    B.need(current or name == role, "Only the exact current path or exact original source-view path")
    values, receipts = {}, []
    for dep in binding["dependencies"]:
        path = dep["canonical_path"] if current else dep["original_paths"][role]
        value, raw = load_object(root, path, dep["identity"])
        B.need(value.get("schema") == dep["schema"], "Exact local dependency schema")
        values[dep["label"]] = value
        receipts.append({"path": path, "identity": B.identity(raw),
                         "historical_local_dependency_only": True,
                         "automatic_manifest_admission": False})
    return values, receipts


def control_projection(row):
    keys = ("index", "new_subject_index", "module", "relative_source", "source", "role",
            "partition", "status", "imports", "options", "audit_namespace",
            "literal_ordered_audits", "audits", "public_type_audit", "public_type_count",
            "evidence_kind")
    return {key: row[key] for key in keys}


def verify_guard_control(value, binding, dependencies):
    expected = binding["expected"]
    B.need(value["schema"] == "P196_ORIGINAL_GUARD29_NATIVE_MANIFEST_V1"
           and value["task"] == "root494839-original-guard29"
           and value["checkpoint_root"] == "research/checkpoints/494839-original-guard29"
           and value["activation_path"] == value["checkpoint_root"] + "/ACTIVATE.json"
           and value["workflow_path"] == ".github/workflows/research-494839-original-guard29-once.yml"
           and value["separate_official_object_checker"] is False
           and value["automatic_retry_allowed"] is False, "Exact inert Guard29 control scope")
    B.need(F.equal(value["limits"], {"timeout_seconds": 1200,
                                    "address_space_bytes": 6442450944, "jobs": 1}),
           "Original Guard29 limits stay historical and literal")
    for key in ("counts", "limits", "runtime", "owner_freeze"):
        B.need(F.equal(value[key], expected[key]), "Exact Guard29 field: " + key)
    selection = dependencies["selection"]
    B.need(selection["schema"] == "P196_ORIGINAL_GUARD29_EXACT_SELECTION_V1"
           and selection["status"] == "FIXED_FOURTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY",
           "Original selection remains disabled metadata")
    rebuilt = dict(selection)
    del rebuilt["status"]
    rebuilt["schema"] = value["schema"]
    rebuilt["selection"] = binding["dependencies"][0]["identity"]
    B.need(F.equal(rebuilt, value), "Complete manifest/selection decoded correspondence")
    selected = value["build_order"]
    B.need(type(selected) is list and len(selected) == 14
           and all(type(row["index"]) is int and type(row["new_subject_index"]) is int
                   for row in selected)
           and [row["index"] for row in selected] == list(range(14))
           and [row["new_subject_index"] for row in selected] == list(range(14))
           and len({row["module"] for row in selected}) == 14
           and F.equal([control_projection(row) for row in selected], expected["planned_sources"]),
           "Complete exact planned source and driver domain")
    for row in selected:
        B.need(B.module(row["module"]) and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
               and row["role"] == "new_guard_source"
               and row["partition"] == "CURRENT_REVIEWED_FRESH_SOURCE"
               and row["status"] == "FRESH_NEW_SOURCE_UNCOMPILED"
               and row["evidence_kind"] == "LEAN_THEOREM_AND_DEFINITION_SOURCE"
               and B.strings(row["imports"]) and B.strings(row["options"])
               and B.strings(row["audits"]) and B.strings(row["literal_ordered_audits"]),
               "Planned original sources remain uncompiled records")
        B.content_pin(row["source"])
        driver = row["public_type_audit"]
        B.content_pin(driver["source"])
        B.need(B.module(driver["module"])
               and driver["relative_source"] == driver["module"].replace(".", "/") + ".lean"
               and F.integer(row["public_type_count"]) and F.integer(driver["public_type_count"])
               and row["public_type_count"] == driver["public_type_count"]
               and F.equal(driver["audits"], row["audits"])
               and F.equal(driver["literal_ordered_audits"], row["audits"]),
               "Complete public type and ordered audit linkage")
    counts = value["counts"]
    B.need(all(F.integer(n) for n in counts.values())
           and counts["new_guard_sources"] == counts["source_processes_max"]
           == counts["imported_type_audits_max"] == 14
           and counts["source_bytes"] == sum(row["source"]["bytes"] for row in selected)
           and counts["driver_bytes"] == sum(row["public_type_audit"]["source"]["bytes"] for row in selected)
           and counts["new_public_types"] == sum(row["public_type_count"] for row in selected) == 82
           and counts["total_source_ordered_axioms"] == sum(len(row["audits"]) for row in selected) == 65
           and counts["restored_qualified_objects"] == counts["saved_git_objects"] == 47
           and counts["native_qualified_objects"] + counts["external_original_objects"] == 47
           and counts["restored_object_bytes"] == counts["native_object_bytes"] + counts["external_object_bytes"]
           == counts["saved_git_object_bytes"] == 34252224, "Complete original finite count arithmetic")
    required_zero(counts, ("first_carrier_objects", "first_carrier_object_bytes",
        "new_external_archive_acquisitions", "external_new_full_public_type_credit",
        "dependency_cache_sources", "bounded_computational_sources", "quarantined_objects",
        "quarantined_type_audits", "old_source_or_type_replays"), "No new provider or prior-source credit")
    B.need(F.equal(value["public_type_audits_by_module"],
                   {row["module"]: row["public_type_audit"] for row in selected}),
           "Complete keyed imported-type driver correspondence")
    subjects = value["source_reviews"]["subjects"]
    B.need(type(subjects) is list and len(subjects) == 14, "Complete original peer domain")
    for row, subject in zip(selected, subjects):
        B.need(all(F.equal(row[key], subject[key]) for key in
                   ("module", "source", "author_api", "independent_peer",
                    "source_authority_binding", "driver_authority")),
               "Literal original source/API/peer/driver joins")
    owner = value["owner_freeze"]
    B.need(owner["root_rechecks_first_native_ownership_before_activation"] is True
           and owner["activation_and_endpoints_owner"] == "Root only",
           "An original conditional owner record is not a present grant")
    return {"historical_planned_sources": 14, "historical_planned_public_types": 82,
            "historical_planned_ordered_axioms": 65, "recorded_separate_official_checker": False,
            "historical_source_statuses": [row["status"] for row in selected],
            "historical_source_identities": [B.content_pin(row["source"]) for row in selected]}


def provider_projection(row):
    return {"module": row["module"], "kind": row["kind"], "source": row["source"],
            "object": row["object"], "status": row["status"],
            "original_qualification_digest": row["original_qualification_digest"],
            "original_qualification_locator": row["original_qualification_locator"],
            "retention": ({"kind": "carrier", "value": row["retained_carrier"]}
                          if "retained_carrier" in row else
                          {"kind": "fully-emitted", "value": row["retained_and_fully_emitted"]})}


def verify_guard_cache(value, binding, dependencies):
    expected = binding["expected"]
    scalars = {key: child for key, child in value.items()
               if child is None or type(child) in (str, bool, int, float)}
    B.need(value["schema"] == "P196_ORIGINAL_GUARD29_FRESH_CACHE_V1"
           and F.equal(scalars, expected["scalars"]), "Every exact original cache scalar and type")
    required_zero(value, ("affine_new_mathematical_or_full_type_credit",
        "dependency_compiler_invocations", "first_carrier_objects_copied",
        "historical_registry_or_ledger_writes", "new_external_archive_acquisitions",
        "old_archive_downloads", "old_original_endpoint_requests", "prior_passed_type_audit_reexecutions",
        "quarantined_original_objects_copied", "quarantined_original_proof_recompilations",
        "restored_provider_compiler_invocations", "root361_new_full_public_type_audits"),
        "Copied historical objects gain no execution or fresh proof credit")
    B.need(value["rows"] == [] and value["verified_new_guard_objects"] == []
           and value["first_carrier_import_rows"] == []
           and value["global_prior_qualification_scope_unchanged"] is True,
           "No successful Guard29 object is invented")
    restored, native, external = (value[k] for k in
        ("restored_rows", "native_restored_rows", "root361_restored_rows"))
    B.need(all(type(rows) is list for rows in (restored, native, external))
           and F.equal([row["module"] for row in restored], expected["restored_order"])
           and F.equal([row["module"] for row in native], expected["native_order"])
           and F.equal([row["module"] for row in external], expected["external_order"])
           and F.equal([provider_projection(row) for row in restored], expected["providers"]),
           "Every copied original provider identity, locator and order")
    by_module = {row["module"]: row for row in native + external}
    B.need(len(native) == value["native_objects_copied"] == 22
           and len(external) == value["root361_objects_copied"] == value["root361_saved_objects_copied"] == 25
           and len(restored) == len(by_module) == value["copied_dependency_count"]
           == value["prior_ready_object_count"] == value["saved_git_objects_copied"] == 47
           and F.equal({row["module"]: row for row in restored}, by_module)
           and F.equal(value["saved_git_restored_rows"], restored)
           and sum(row["object"]["bytes"] for row in restored) == value["required_prior_object_bytes"] == 34252224,
           "Exact native/external/saved partition and object-byte census")
    for row in restored:
        B.need(B.module(row["module"]) and B.strings(row["imports"])
               and row["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"
               and row["original_qualification_scope_unchanged"] is True,
               "Only the original copied qualification is retained")
        for key in ("source", "object", "original_qualification_digest"):
            B.content_pin(row[key])
        required_zero(row, ("historical_registry_or_ledger_writes", "imported_type_audit_invocations",
            "new_external_archive_acquisitions", "new_full_public_type_credit", "old_archive_downloads",
            "original_endpoint_requests", "provider_compiler_invocations", "source_compiler_invocations"),
            "No copied-provider re-execution")
        if "new_mathematical_credit" in row:
            required_zero(row, ("new_mathematical_credit",), "Affine copies confer no new proof")
        locator = row["original_qualification_locator"]
        B.content_pin(locator["document"])
        B.need(type(locator["path"]) is list and locator["path"]
               and all((type(x) is str and x) or (type(x) is int and x >= 0) for x in locator["path"]),
               "Exact typed original qualification locator")
        if "retained_carrier" in row:
            carrier = row["retained_carrier"]
            B.need(carrier["module"] == row["module"]
                   and F.equal(B.content_pin(carrier["object"]), B.content_pin(row["object"]))
                   and F.equal(B.content_pin(carrier["source"]), B.content_pin(row["source"]))
                   and B.safe_path(carrier["retained_path"]), "Exact original carrier/source/object linkage")
            B.content_pin(carrier["payload"])
            if carrier["route"] == "RAW_GIT":
                B.need(F.equal(B.content_pin(carrier["payload"]), B.content_pin(row["object"])),
                       "Raw carrier preserves the exact object")
            else:
                B.need(carrier["route"] == "BOUNDED_ZLIB_GIT", "Only the literal compressed-carrier route")
                B.content_pin(carrier["carrier_descriptor"])
        else:
            retained = row["retained_and_fully_emitted"]
            B.need(B.safe_path(retained["path"])
                   and F.equal(B.content_pin(retained["pin"]), B.content_pin(row["object"])),
                   "Complete emitted original object identity")
    manifest = dependencies["manifest"]
    B.need(manifest["schema"] == "P196_ORIGINAL_GUARD29_NATIVE_MANIFEST_V1"
           and manifest["counts"]["restored_qualified_objects"] == len(restored)
           and manifest["counts"]["restored_object_bytes"] == value["required_prior_object_bytes"],
           "The cache is linked to the exact original Guard29 plan, not a success result")
    for key in set(manifest).intersection(value) - {"schema"}:
        B.need(F.equal(manifest[key], value[key]), "Original cache/control shared field: " + key)
    return {"historical_copied_objects": 47, "historical_native_copies": 22,
            "historical_external_copies": 25, "historical_new_guard_objects": 0,
            "historical_provider_source_identities": [B.content_pin(row["source"]) for row in restored],
            "original_failed_or_unentered_sources_not_admitted": True}


def verify_ffba_selection(value, selected, dependency):
    B.need(dependency["schema"] == "FFBA_FRESH_FIVE_SOURCE_ONLY_SELECTION_V1"
           and dependency["status"] == "PREPARED_INACTIVE_NATIVE_ZERO"
           and type(dependency["source_count"]) is int and dependency["source_count"] == 5,
           "Exact source-only selection remains inactive")
    sources = dependency["ordered_sources"]
    B.need(type(sources) is list and len(sources) == len(selected) == 5
           and [row["index"] for row in sources] == list(range(1, 6))
           and all(type(row["index"]) is int for row in sources)
           and F.equal(dependency["audit_vector"], [len(row["ordered_audits"]) for row in selected])
           and dependency["source_dependency_edges"] == []
           and F.equal(dependency["provider_catalog"], value["provider_catalog"])
           and dependency["copied_provider_count"] == value["provider_policy"]["total_initial_providers"] == 319
           and dependency["required_provider_count"] == value["provider_policy"]["required_provider_count"] == 318,
           "Exact five-source selection and copied-provider linkage")
    for row, target in zip(sources, selected):
        required_zero(row, ("native_entries",), "No source-only native entry")
        B.need(row["module"] == target["module"]
               and F.equal(B.content_pin(row["source"]), B.content_pin(target["source"]))
               and F.equal(row["imports"], target["imports"])
               and F.equal(row["audits"], target["ordered_audits"])
               and row["source_review"]["status"] == "CLOSED_SOURCE_PEER_NATIVE_PENDING",
               "Every selected source, import and named audit stays literal")


def verify_continuation(policy, selected):
    B.need(policy["schema"] == "FFBA_REPAIR01_FUTURE_ROWS_AND_FRESH_ACTUAL_FIRST_ENTRY_POLICY_V1"
           and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
           and policy["original_root_files_preserved"] is True and policy["source_bytes_unchanged"] is True
           and type(policy["maximum_continuation_claims_per_source"]) is int
           and policy["maximum_continuation_claims_per_source"] == 1,
           "Original continuation metadata cannot grant recursion or retries")
    required_zero(policy, ("accepted_provider_compiles", "accepted_provider_replays",
                           "old_global_file_overwrites"), "No copied-provider replay or old-file mutation")
    contracts = policy["source_contracts"]
    B.need(type(contracts) is list and len(contracts) == 1
           and policy["continued_target_indices"] == [1] and policy["fresh_target_indices"] == [2],
           "Exactly one original zero-entry continuation and one separate fresh target")
    row, source = contracts[0], selected[0]
    B.need(row["module"] == source["module"]
           and F.equal(B.content_pin(row["source"]), B.content_pin(source["source"]))
           and F.equal(row["ordered_audits"], source["ordered_audits"])
           and row["Root_adoption_outcome"]["status"] == "UNENTERED_BLOCKED"
           and row["original_summary_row"]["status"] == "UNENTERED_BLOCKED"
           and row["recursive_continuation"] is False, "Original unentered provenance remains unentered")
    required_zero(row, ("original_native_entries",), "No old source entry inferred")
    required_zero(row["Root_adoption_outcome"], ("invocations",), "Original adoption stays zero-entry")
    required_zero(row["original_summary_row"], ("invocations",), "Original summary stays zero-entry")
    raw = row["original_binding_full_utf8"].encode("utf-8")
    B.need(F.equal(B.identity(raw), B.content_pin(row["original_binding_identity"])),
           "Complete literal original binding-string inverse")
    bound = F.strict(raw)
    F.scan(bound)
    B.need(bound["module"] == row["module"]
           and F.equal(B.content_pin(bound["source"]), B.content_pin(row["source"]))
           and F.equal(bound["ordered_audits"], row["ordered_audits"])
           and bound["global_entry_path"] == row["original_global_path"]
           and row["original_global_path"] != row["proposed_once_only_continuation_path"]
           and B.safe_path(row["original_global_path"]) and B.safe_path(row["proposed_once_only_continuation_path"]),
           "Original bound bytes and proposed path remain distinct metadata")


def verify_ffba_control(value, binding, dependencies):
    expected = binding["expected"]
    B.need(value["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
           and value["repository"] == "taco-jpg/p196-algorithm"
           and value["status"] == binding["recorded_status"],
           "Exact FFBA prepared/frozen status, never a success or present grant")
    for key in ("limits", "runtime", "checker", "allowed_axioms", "source_selection", "preparation", "read_only_route"):
        B.need(F.equal(value[key], expected[key]), "Complete literal FFBA field: " + key)
    B.need(F.equal(value["limits"], {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
           and F.equal(value["allowed_axioms"], ["propext", "Classical.choice", "Quot.sound"])
           and value["runtime"]["version"] == "4.19.0"
           and value["checker"]["tag"] == "v4.19.0", "Original resource, runtime, checker and axiom gates")
    required_zero(value, ("repository_api_mutations",), "No original repository mutation")
    required_zero(value["preparation"], ("artifact_payload_acquisitions", "controller_native_executions",
        "original_job_log_endpoint_calls", "repository_ref_mutations", "source_entries"),
        "Preparation does not execute or acquire original payloads")
    provider = value["provider_policy"]
    scalars = {k: v for k, v in provider.items() if v is None or type(v) in (str, bool, int, float)}
    B.need(F.equal(scalars, expected["provider_scalars"]), "Exact copied-provider qualification")
    required_zero(provider, ("accepted_source_compiles", "accepted_source_replays"), "No accepted-provider replay")
    route = value["read_only_route"]
    B.need(route["API_methods"] == "GET_ONLY" and route["standard_token_only"] is True
           and type(route["request_hard_cap"]) is int and route["request_hard_cap"] == 750
           and type(route["entry_request_reserve"]) is int and route["entry_request_reserve"] == 150
           and F.equal(route["permissions"], {"actions": "read", "contents": "read", "issues": "read"}),
           "Historical network restrictions remain literal data")
    required_zero(route, ("runner_repository_mutations",), "No historical runner mutation")
    selection = value["source_selection"]
    selected = selection["source_order"]
    count = selection["source_count"]
    B.need(type(count) is int and count in (2, 5) and type(selected) is list and len(selected) == count
           and len({row["module"] for row in selected}) == count
           and [row["target_index"] for row in selected] == list(range(1, count + 1))
           and all(type(row["target_index"]) is int for row in selected), "Exact ordered planned target domain")
    required_zero(selection, ("native_entries_at_preparation",), "No preparation source entry")
    audits = [len(row["ordered_audits"]) for row in selected]
    B.need(F.equal(selection["inline_audit_vector"], audits)
           and F.equal(selection["imported_audit_vector"], audits), "Exact ordered planned audit counts")
    for row in selected:
        B.need(B.module(row["module"]) and B.strings(row["imports"])
               and B.strings(row["ordered_audits"]) and row["ordered_audits"]
               and len(set(row["ordered_audits"])) == len(row["ordered_audits"]),
               "Exact original module/import/ordered audit metadata")
        B.content_pin(row["source"])
        if row["predecessor"] is not None:
            B.content_pin(row["predecessor"])
    edges = selection["selected_target_dependencies"]
    B.need(type(edges) is list and len(edges) == (1 if count == 2 else 0), "Exact planned dependency domain")
    for edge in edges:
        B.need(set(edge) == {"child", "parent"} and type(edge["parent"]) is int
               and type(edge["child"]) is int and 1 <= edge["parent"] < edge["child"] <= count
               and selected[edge["parent"] - 1]["module"] in selected[edge["child"] - 1]["imports"],
               "A prior selected provider is a requirement, not an actual PASS")
    if "source-selection" in dependencies:
        B.need(F.equal(selection["authoritative_source_only_selection"], binding["dependencies"][0]["identity"]),
               "Whole original source-only selection identity")
        verify_ffba_selection(value, selected, dependencies["source-selection"])
    policy = value.get("zero_entry_continuation_policy")
    B.need(F.equal(policy, expected["continuation"]), "Complete original continuation policy remains literal")
    if policy is not None:
        verify_continuation(policy, selected)
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(audits),
            "historical_manifest_status": value["status"],
            "historical_continuation_proposal": policy is not None,
            "historical_source_identities": [B.content_pin(row["source"]) for row in selected],
            "current_continuation_authority": False}


def verify_metadata(value, binding, dependencies):
    B.need(type(value) is dict and value.get("schema") == binding["schema"]
           and value.get("status") == binding["recorded_status"]
           and sorted(value) == binding["top_level_keys"]
           and F.equal(F.scan(value), binding["metadata_census"]),
           "Complete original schema, field domain, status and typed metadata census")
    if binding["kind"] == "guard29-control":
        metadata = verify_guard_control(value, binding, dependencies)
    elif binding["kind"] == "guard29-copy-cache":
        metadata = verify_guard_cache(value, binding, dependencies)
    else:
        B.need(binding["kind"] == "ffba-planned-control", "No unknown historical kind")
        metadata = verify_ffba_control(value, binding, dependencies)
    return {**metadata, "complete_nested_identity_fields": binding["metadata_census"]["complete_identities"],
            "historical_status_fields": B.status_fields(value), "historical_fields_only": True,
            "current_compilation_claimed": False, "current_official_replay_credit": 0,
            "native_invocations": 0, "native_acceptance": False, "proof_promotion": False,
            "runtime_authority_granted": False, "source_or_object_execution": False,
            "external_payloads_rehashed": False, "current_origin_profile_admitted": False}


def inspect(name, value, rows, *, root, validator_role=None):
    role = name if validator_role is None else validator_role
    selected_role = type(role) is str and role in ROLE_BODIES
    selected_path = type(name) is str and name in {r["canonical_path"] for r in EXPECTED.values()}
    exclusive = (type(value) is dict and type(value.get("schema")) is str
                 and value["schema"] in EXCLUSIVE_SCHEMAS)
    if not selected_role and not selected_path and not exclusive:
        return None
    scope = "exact fixed177 historical bytes, original roles and local links; no current native authority"
    try:
        B.need(B.safe_path(role) and role in ROLE_BODIES, "Exact original manifest role required")
        binding = bindings()[ROLE_BODIES[role]]
        B.need(name in (binding["canonical_path"], role), "Exact current or original source-view path required")
        parsed, raw = load_object(root, name, binding["identity"])
        B.need(F.equal(parsed, value), "Typed parsed JSON differs from complete original bytes")
        dependencies, receipts = local_dependencies(root, name, role, binding)
        metadata = verify_metadata(parsed, binding, dependencies)
        current = name == binding["canonical_path"]
        observed = B.identity(raw)
        rows.append({"manifest": name, "declared_path": role, "resolved_path": name,
                     "role": "fixed177-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_payload_authenticated": current, "historical_source_view": not current,
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"],
                "current_payload_authenticated": current, "historical_source_view": not current,
                "local_dependency_receipts": receipts, **metadata,
                "note": "Exact original controls, copied-provider scopes and planned source records remain historical. "
                        "An original source-view read does not authenticate a current payload. No selection dependency "
                        "gains automatic admission, and no source, object, archive, runtime or authority is invoked."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False,
                "current_official_replay_credit": 0, "runtime_authority_granted": False,
                "current_origin_profile_admitted": False}


# Additive fixed176 historical admission; the complete predecessor remains literal.
_fixed176_predecessor_inspect = inspect

def inspect(name, value, rows, *, root, validator_role=None):
    from audit_fixed176_manifests import inspect as inspect_fixed176
    observed = inspect_fixed176(name, value, rows, root=root, validator_role=validator_role)
    if observed is not None:
        return observed
    return _fixed176_predecessor_inspect(name, value, rows, root=root, validator_role=validator_role)
