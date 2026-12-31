"""Audit exact historical 494839 controls and retained custody.

The binding table is a finite inventory from commit 65521c1032c7b0bd1d9aafb038c76923264d5cab.
A control's provider fingerprints describe its original proposed execution; they
are not local paths, newly acquired objects, or proof acceptance. Existing
Native43 metadata validation is reused for the three identical legacy bodies.
"""
import collections
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import stat
import zipfile

import audit_native43_original_manifests as native43
import lean_source

DATA_PATH = "tools/native494839_control_bindings.json"
DATA_PIN = ("14bdd0679ec0e19e07953c5e30aca2cfb708a9c4", "1238982c22471ad43cc6c9f7889735127558834ee0c55c407290e446e878007d", 93314)
OBSERVED_COMMIT = "65521c1032c7b0bd1d9aafb038c76923264d5cab"
RECOGNIZED = frozenset(json.loads(r'''[
  "research/checkpoints/494839-native311/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native46-cp441/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native47-cp443/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native47-cp443/control-peer/reviewed-manifest.json",
  "research/checkpoints/494839-native47-cp443/preparation/manifest47_template.json",
  "research/checkpoints/494839-native47-preentry-cp444/originals/PREVIOUS_NATIVE40_MANIFEST.json",
  "research/checkpoints/494839-native47-preentry-cp444/originals/PREVIOUS_NATIVE41_MANIFEST.json",
  "research/checkpoints/494839-native47-preentry-cp444/originals/PREVIOUS_NATIVE42_EXECUTED_MANIFEST.json",
  "research/checkpoints/494839-native47-preentry-cp444/originals/PREVIOUS_NATIVE43_MANIFEST.json",
  "research/checkpoints/494839-native47-preentry-cp444/originals/UNACTIVATED_NATIVE42_MANIFEST.json",
  "research/checkpoints/494839-native48-cp445/control_peer/reviewed_data/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native48-cp445/frozen/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native48-evidence-52691481768/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native48-evidence-cp447/recovered/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native49-cp449/controls/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native49-preentry-cp450/executed49_controls/manifest.json",
  "research/checkpoints/494839-native50-cp451/controls/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native50-cp451/preparation/MANIFEST_PREPARATION.json",
  "research/checkpoints/494839-native50-evidence-52701461618/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native51-cp455/controls/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native51-cp455/packet/MANIFEST.template.json",
  "research/checkpoints/494839-native51-cp455/packet/MANIFEST_PREPARATION.json",
  "research/checkpoints/494839-native51-evidence-52708410306/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native51-receipts-cp457/native51/recovered/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE40_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE41_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE42_EXECUTED_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE43_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE44_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE45_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE46_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE47_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE48_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE49_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE50_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/PREVIOUS_NATIVE51_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native52-evidence-52718642861/originals/UNACTIVATED_NATIVE42_MANIFEST.json",
  "research/checkpoints/494839-native52-prepared-cp459/authenticated-capture/RESTORE_MANIFEST.observed.json",
  "research/checkpoints/494839-native52-prepared-cp459/control/RESTORE_MANIFEST.template.json",
  "research/checkpoints/494839-native52-prepared-cp459/final/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native52-receipts-and-repair-cp461/recovered/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/PUBLICATION_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE40_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE41_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE42_EXECUTED_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE43_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE44_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE45_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE46_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE47_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE48_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE49_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE50_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE51_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/PREVIOUS_NATIVE52_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/RESTORE_MANIFEST.json",
  "research/checkpoints/494839-native53-evidence-52729213828/originals/UNACTIVATED_NATIVE42_MANIFEST.json",
  "research/checkpoints/494839-native53-prepared-cp463/capture/RESTORE_MANIFEST.draft.json",
  "research/checkpoints/494839-native53-prepared-cp463/controls/RESTORE_MANIFEST.DRAFT.json",
  "research/checkpoints/494839-native53-prepared-cp463/controls/RESTORE_MANIFEST.frozen.json",
  "research/checkpoints/494839-source-progress-cp440/native46-preparation/manifest46_template.json",
  "research/checkpoints/494839-source-progress-cp440/original57-sixteen-tail/packet/SOURCE_MANIFEST.json"
]'''))
identity = native43.identity
need = native43.need
safe = native43.safe
digest = native43.digest
module = native43.module


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def pin_tuple(pin):
    return pin["git_blob"], pin["sha256"], pin["bytes"]


def regular(root, name):
    need(safe(name), "unsafe retained path")
    target = root / name
    need(target.resolve() == target and target.is_file() and not target.is_symlink(),
         "missing or aliased retained path: " + name)
    return target


def read_exact(root, name, pin, mode="100644"):
    target = regular(root, name)
    info = target.stat()
    need(stat.S_ISREG(info.st_mode) and
         ("100755" if info.st_mode & 0o111 else "100644") == mode,
         "retained file mode differs: " + name)
    need(info.st_size == pin["bytes"], "retained byte count differs: " + name)
    raw = target.read_bytes()
    need(identity(raw) == pin_tuple(pin), "retained file identity differs: " + name)
    return raw


def inventory(root):
    raw = regular(root, DATA_PATH).read_bytes()
    need(identity(raw) == DATA_PIN, "fixed control binding table differs")
    data = parse(raw)
    need(data["schema"] == "p196-native494839-control-custody-bindings-v1"
         and data["observed_commit"] == OBSERVED_COMMIT
         and set(data["bindings"]) == RECOGNIZED and len(data["profiles"]) == 25
         and len(data["retained_sources"]) == 69,
         "finite control inventory scope differs")
    return data


def fingerprints(value):
    """Validate identity syntax only. Never fetch or infer local custody."""
    total = 0
    if isinstance(value, list):
        return sum(fingerprints(item) for item in value)
    if not isinstance(value, dict):
        return 0
    if "bytes" in value and "sha256" in value:
        need(type(value["bytes"]) is int and value["bytes"] >= 0
             and digest(value["sha256"], 64)
             and ("git_blob" not in value or digest(value["git_blob"], 40)),
             "malformed historical identity fingerprint")
        total += 1
    return total + sum(fingerprints(item) for item in value.values())


def content_pin(value, git=True, *, allow_empty=False):
    need(isinstance(value, dict) and type(value.get("bytes")) is int
         and value["bytes"] >= (0 if allow_empty else 1) and digest(value.get("sha256"), 64)
         and (not git or digest(value.get("git_blob"), 40)),
         "malformed historical content pin")
    if value["bytes"] == 0:
        need(value["sha256"] == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
             and ("git_blob" not in value or
                  value["git_blob"] == "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"),
             "noncanonical empty historical reference")


def imports_and_modules(records):
    names = [item["module"] for item in records]
    need(len(names) == len(set(names)) and all(module(name) for name in names),
         "duplicate or malformed declared module")
    for item in records:
        need(isinstance(item["imports"], list)
             and all(isinstance(name, str) and bool(name) for name in item["imports"]),
             "malformed import metadata")
    return set(names)


def provider_metadata(item):
    content_pin(item["source"])
    content_pin(item["object"], git=False)
    need(item["destination"] == item["module"].replace(".", "/") + ".olean",
         "provider destination does not match module")
    provider = item["provider"]
    kind = provider["kind"]
    original = item["object"]
    if kind == "direct_authenticated_git_blob":
        content_pin(provider["object_blob"])
        direct = provider["object_blob"]
        need((direct["bytes"], direct["sha256"]) == (original["bytes"], original["sha256"])
             and ("git_blob" not in original or direct["git_blob"] == original["git_blob"]),
             "direct provider fingerprint differs from declared object")
    elif kind == "original_partial_archive_member":
        part = provider["member_manifest"]
        content_pin(part, git=False)
        need((part["bytes"], part["sha256"]) == (original["bytes"], original["sha256"])
             and safe(provider["member"]) and safe(provider["archive"])
             and part["archive_type"] == "regular",
             "original archive member identity differs")
    elif kind == "retained_gzip_carriers":
        content_pin(provider["compressed"])
        parts = provider["parts"]
        need(isinstance(parts, list) and bool(parts), "missing gzip part metadata")
        offset = 0
        for index, part in enumerate(parts):
            need(part["index"] == index and part["offset"] == offset,
                 "gzip part index or offset differs")
            content_pin(part["part"])
            content_pin(part["carrier"])
            offset += part["part"]["bytes"]
        need(offset == provider["compressed"]["bytes"], "gzip part length sum differs")
    elif kind == "retained_zlib_base64_chunks":
        content_pin(provider["compressed"], git=False)
        parts = provider["parts"]
        need(isinstance(parts, list) and bool(parts), "missing zlib part metadata")
        names = [part["path"] for part in parts]
        need(len(names) == len(set(names)) and all(safe(name) for name in names),
             "unsafe or duplicate zlib part path")
        for part in parts:
            content_pin(part)
    else:
        raise ValueError("unsupported original provider kind")


def verify_native(value, profile, data):
    subjects = value["subjects"]
    providers = value["providers"]
    need(value["repository"] == "taco-jpg/p196-algorithm", "repository differs")
    for key in ("schema", "status", "branch", "inspected_head", "limits", "execution_order"):
        need(value[key] == profile[key], "historical control field differs: " + key)
    need(value["inspected_head"] is None or digest(value["inspected_head"], 40),
         "malformed original inspected head")
    need(len(subjects) == profile["subject_count"]
         and len(providers) == value["provider_count"] == profile["provider_count"]
         and sum(item["object"]["bytes"] for item in providers)
             == value["provider_raw_bytes"] == profile["provider_raw_bytes"],
         "declared subject/provider coverage differs")
    sm = imports_and_modules(subjects)
    pm = imports_and_modules(providers)
    need(not sm & pm, "subject/provider overlap")
    need(collections.Counter(item.get("entry_status", item.get("status")) for item in subjects)
         == profile["subject_status_counts"], "original subject dispositions differ")
    need(collections.Counter(item["provider"]["kind"] for item in providers)
         == profile["provider_kind_counts"], "original provider-kind partition differs")
    seen = set(pm)
    for item in subjects:
        content_pin(item["source"])
        need(item["relative_source"] == item["module"].replace(".", "/") + ".lean"
             and isinstance(item["audits"], list) and bool(item["audits"])
             and all(isinstance(name, str) and bool(name) for name in item["audits"]),
             "subject source/audit metadata differs")
        need(all(not name.startswith("P196.") or name in seen for name in item["imports"]),
             "subject order has an unresolved project dependency")
        seen.add(item["module"])
    for item in providers:
        provider_metadata(item)
        need(all(not name.startswith("P196.") or name in pm for name in item["imports"]),
             "provider metadata imports a missing provider")
    need(value["runtime"]["archive"]["sha256"]
         == "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
         and value["legacy_checkout_archive"]["transport_only"] is True,
         "original runtime/transport qualification differs")
    legacy = data["legacy_metadata_profiles"].get(profile["git_blob"])
    if legacy is not None:
        # Reuse the existing checker on the exact same three legacy bodies.
        # Its separate ZIP inspect function is not invoked here.
        native43.verify_metadata(value, pin_tuple(profile) + tuple(legacy))
    return subjects


def verify_preparation(value, profile):
    need(list(value) == profile["fields"], "preparation field coverage/order differs")
    need(value["schema"] == profile["schema"], "preparation schema differs")
    for key, item in value.items():
        if key == "schema":
            continue
        if isinstance(item, list):
            need(bool(item), "empty declared preparation custody list")
            ids = []
            for row in item:
                content_pin(row, allow_empty=True)
                ids.append(row["git_blob"])
            need(len(ids) == len(set(ids)), "duplicate preparation custody reference")
        else:
            content_pin(item)
    # These are original remote custody references, not checkout paths.
    return {"historical_preparation_references": fingerprints(value)}


def retained_subjects(root, manifest, subjects, data, rows, check):
    retained = 0
    for item in subjects:
        content_pin(item["source"])
        location = data["retained_sources"].get(item["source"]["git_blob"])
        if location is None:
            continue
        need(pin_tuple(location) == pin_tuple(item["source"]),
             "retained source disagrees with its historical source pin")
        raw = read_exact(root, location["path"], location, location["mode"])
        need(lean_source.imports(raw.decode("utf-8")) == item["imports"],
             "retained source imports differ from original declaration")
        check(manifest, location["path"], location["sha256"], location["bytes"],
              role="transported-file", expected_git_blob=location["git_blob"])
        rows[-1]["role"] = "native494839-retained-selected-source"
        retained += 1
    return retained


def verify_source(value, profile):
    need(value["schema"] == profile["schema"] and value["status"] == profile["status"]
         and value["logical_root"] == profile["logical_root"]
         and value["counts"] == profile["counts"]
         and value["operations"] == profile["operations"]
         and all(type(n) is int and n == 0 for n in value["operations"].values()),
         "source-only original scope differs")
    subjects = value["subjects"]
    imports_and_modules(subjects)
    need(len(subjects) == value["counts"]["subjects"] == 2,
         "source-only subject count differs")
    count = 0
    for item in subjects:
        content_pin(item["source"])
        need(item["status"] == "SOURCE_ONLY_UNINVOKED"
             and item["remote_readback"] is True
             and item["relative_source"] == "source/" + item["module"].replace(".", "/") + ".lean",
             "source-only original source disposition differs")
        ordered = item["ordered_audits"]
        qualified = item["qualified_audits"]
        need(isinstance(ordered, list) and len(ordered) == len(qualified)
             and all(a.startswith("#print axioms ") and
                     a.removeprefix("#print axioms ") == b.rsplit(".", 1)[-1]
                     for a, b in zip(ordered, qualified)),
             "declared audit order/qualified endpoints differ")
        count += len(ordered)
    need(count == value["counts"]["ordered_audits"] == 13,
         "source-only audit coverage differs")
    return subjects


def publication_index(value, index, scope):
    need(value["schema"] == "P196_NATIVE53_IMMUTABLE_EVIDENCE_PUBLICATION_V1"
         and value["status"] == "EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION"
         and value["repository"] == "taco-jpg/p196-algorithm"
         and value["source_dispositions"] == "NOT_ASSESSED"
         and value["native_run"] == 52729213828 and value["artifact_id"] == 18232675905
         and value["compiler_or_provider_invocations"] == 0
         and value["original_batch_synthesized"] is False
         and value["automatic_retry"] is False
         and value["git_ref_updates"] == value["issue_or_comment_writes"] == 0,
         "original immutable-publication scope differs")
    published = value["published_files"]
    zipped = value["zip_only_files"]
    need(len(published) == value["published_file_count"] == scope["published_files"]
         and len(zipped) == value["zip_only_file_count"] == scope["zip_only_files"],
         "publication partition counts differ")
    all_rows = published + zipped
    names = [row["path"] for row in all_rows]
    need(len(names) == len(set(names)) and all(safe(name) for name in names),
         "publication paths overlap or are unsafe")
    for row in all_rows:
        content_pin(row) if row["bytes"] else need(
            row["bytes"] == 0 and digest(row["sha256"], 64) and digest(row["git_blob"], 40),
            "malformed empty-file pin")
        need(row["git_mode"] in ("100644", "100755"), "nonregular published mode")
    for row in published:
        need(row["published_git_blob"] == row["git_blob"], "published identity differs")
    for row in zipped:
        need("zip_member" in row, "archive-only row lacks original ZIP identity")
    indexed = {row["path"]: row for row in index["files"]}
    normalized = {row["path"]: {k: v for k, v in row.items() if k != "published_git_blob"}
                  for row in all_rows if row["path"] != "FILE_INDEX.json"}
    need(len(indexed) == len(index["files"]) == index["file_count"] == scope["index_files"]
         and indexed == normalized
         and index["root"] == value["evidence_root"]
         and index["schema"] == "p196.evidence-file-sha-index.v1"
         and index["original_file_count"] == scope["original_members"]
         and index["original_uncompressed_bytes"] == scope["original_uncompressed_bytes"]
         and index["source_dispositions"] == "NOT_ASSESSED",
         "complete original publication/index correspondence differs")
    return published, zipped, [row for row in all_rows if "zip_member" in row]


def verify_zip(archive, members, expected_bytes):
    """Read only exact members; never extract files or execute retained objects."""
    by_name = {row["zip_member"]["original_zip_name"]: row for row in members}
    need(len(by_name) == len(members) and all(safe(name) for name in by_name),
         "unsafe or duplicate declared original ZIP name")
    allowed_dirs = {str(parent) + "/" for name in by_name
                    for parent in PurePosixPath(name).parents if str(parent) != "."}
    with zipfile.ZipFile(io.BytesIO(archive)) as source:
        infos = source.infolist()
        names = [info.filename for info in infos]
        need(len(names) == len(set(names)), "duplicate actual ZIP names")
        files = [info for info in infos if not info.is_dir()]
        need({info.filename for info in files} == set(by_name)
             and sum(info.file_size for info in files) == expected_bytes,
             "whole original ZIP member coverage/length differs")
        for info in infos:
            need(not info.flag_bits & 1 and not stat.S_ISLNK(info.external_attr >> 16),
                 "encrypted or symlink ZIP member")
            if info.is_dir():
                need(info.filename in allowed_dirs and info.file_size == 0,
                     "unexpected ZIP directory")
        for info in files:
            row = by_name[info.filename]
            original = row["zip_member"]
            need(info.file_size == row["bytes"] == original["declared_bytes"]
                 and info.compress_type == original["compression"]
                 and f"{info.CRC:08x}" == original["crc32"]
                 and (info.external_attr >> 16) == original["original_unix_mode"],
                 "original ZIP member metadata differs")
            raw = source.read(info)
            need(identity(raw) == pin_tuple(row), "original ZIP member bytes differ")
    return len(files)


def verify_publication(root, name, value, data, rows, check):
    scope = data["publication"]
    need(name == scope["path"], "publication path differs")
    index_pin = scope["index"]
    raw_index = read_exact(root, index_pin["path"], index_pin)
    need(pin_tuple(value["complete_file_index"]) == pin_tuple(index_pin),
         "publication index pin differs")
    index = parse(raw_index)
    published, zipped, members = publication_index(value, index, scope)
    prefix = value["evidence_root"] + "/"
    archive = None
    for row in published:
        raw = read_exact(root, prefix + row["path"], row, row["git_mode"])
        check(name, prefix + row["path"], row["sha256"], row["bytes"],
              role="transported-file", expected_git_blob=row["git_blob"])
        rows[-1]["role"] = "native494839-original-published-file"
        if row["path"] == "original_artifact.zip":
            need(pin_tuple(row) == pin_tuple(value["whole_original_zip"]), "original ZIP pin differs")
            archive = raw
    need(archive is not None, "original ZIP not retained")
    count = verify_zip(archive, members, scope["original_uncompressed_bytes"])
    need(count == scope["original_members"], "original ZIP count differs")
    for row in zipped:
        rows.append({"manifest": name, "declared_path": row["path"],
                     "resolved_path": prefix + "original_artifact.zip!" + row["zip_member"]["original_zip_name"],
                     "role": "native494839-original-archive-only-file",
                     "expected_sha256": row["sha256"], "actual_sha256": row["sha256"],
                     "bytes": row["bytes"], "status": "verified-historical-archive-member",
                     "detail": "Exact retained original ZIP bytes checked; historical status unchanged."})
    return {"published_files_rehashed": len(published), "original_zip_members_rehashed": count,
            "archive_only_files_rehashed": len(zipped),
            "published_olean_files_rehashed": sum(row["path"].endswith(".olean") for row in published),
            "source_dispositions": "NOT_ASSESSED"}


def inspect(name, value, rows, *, check, root):
    if name not in RECOGNIZED:
        return None
    root = Path(root).resolve()
    # Unknown paths do not gain admission from a directory or schema prefix.
    # Keep normal fallback behavior for all unlisted files.
    try:
        data = inventory(root)
    except (ValueError, TypeError, KeyError, OSError) as error:
        return {"path": name, "schema": "native494839-exact-control-custody",
                "status": "needs-schema-review", "error": str(error)}
    binding = data["bindings"].get(name)
    if binding is None:
        return None
    result = {"path": name, "schema": "native494839-exact-control-custody",
              "status": "needs-schema-review", "compiler_acceptance_claimed": False,
              "new_provider_acquisition": False, "native_invocations": 0,
              "proof_promotion": False, "original_control_status": None}
    try:
        profile = data["profiles"][binding["git_blob"]]
        raw = read_exact(root, name, profile, binding["mode"])
        actual = parse(raw)
        need(actual == value, "supplied manifest differs from exact retained bytes")
        need(actual["schema"] == profile["schema"], "typed original schema differs")
        need(fingerprints(actual) == profile["reference_fingerprints"],
             "historical reference fingerprint coverage differs")
        check(name, name, profile["sha256"], profile["bytes"], role="transported-file",
              expected_git_blob=profile["git_blob"])
        rows[-1]["role"] = "native494839-original-control"
        kind = profile["kind"]
        result["original_control_status"] = actual.get("status")
        result["original_schema"] = actual["schema"]
        result["reference_fingerprints_validated"] = profile["reference_fingerprints"]
        if kind == "native":
            subjects = verify_native(actual, profile, data)
            kept = retained_subjects(root, name, subjects, data, rows, check)
            result.update(selected_sources=len(subjects),
                          retained_selected_sources_rehashed=kept,
                          external_selected_source_fingerprints=len(subjects)-kept,
                          historical_provider_fingerprints=len(actual["providers"]),
                          provider_payloads_rehashed=False,
                          runtime_payloads_rehashed=False)
        elif kind == "preparation":
            result.update(verify_preparation(actual, profile))
        elif kind == "source":
            subjects = verify_source(actual, profile)
            kept = retained_subjects(root, name, subjects, data, rows, check)
            need(kept == len(subjects), "source-only packet lacks exact retained source custody")
            result.update(retained_selected_sources_rehashed=kept,
                          ordered_audit_endpoints=len(subjects[0]["ordered_audits"])+len(subjects[1]["ordered_audits"]))
        elif kind == "publication":
            result.update(verify_publication(root, name, actual, data, rows, check))
        else:
            raise ValueError("unknown fixed manifest kind")
        result["status"] = "inspected-archive-metadata"
        result["note"] = ("Exact historical controls and the explicitly counted retained bytes checked. "
                          "Other source/provider/runtime identities remain historical metadata only; "
                          "uncompiled, unactivated, failed and measured-repair qualifications are unchanged.")
    except (ValueError, TypeError, KeyError, OSError, UnicodeError,
            zipfile.BadZipFile, RuntimeError) as error:
        result["error"] = str(error)
    return result
