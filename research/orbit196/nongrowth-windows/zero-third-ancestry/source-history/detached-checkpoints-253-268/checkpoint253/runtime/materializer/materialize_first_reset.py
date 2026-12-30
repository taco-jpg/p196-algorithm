#!/usr/bin/env python3
"""Pinned first-reset DATA materialization only. No native/preparation launch."""
import argparse
import base64
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

PINS = json.loads(r'''{"manifest":{"bytes":25919,"sha256":"6ee1cf82fe193a9812d7fd353fb3d83413d4b639e4c1ece9778d588af1290e39","git_blob":"609d4ddd98df4ac3dc91495c881aa522ee9a3985"},"carrier":{"bytes":2586185,"sha256":"ba102abd7ce361021337fb8f85d847fcbd32261582f66703c408e9d569c24cf0","git_blob":"82b3b0cd44f7ef12f5360df56cbaf393b183aba0"},"handoff":{"bytes":21233,"sha256":"fa5184cc6a32c5b75537729e39ffc9db49d617ba0dccba57e4328e273bd4fab9","git_blob":"07391ef9a0db9712cdc7c79044468bd49fc0d84e"},"baseline_input":{"bytes":39005,"sha256":"92671e1d7aff776013674ab4a30642bfc2cd974a9b20c839c9a79abf31ba51e8","git_blob":"bdacfd74799fab8579c853edf933b0b25873e158"},"baseline_plan":{"bytes":26116,"sha256":"25a33ed6cc039e0cbbb6993aa4d319833ca7a9b5328ed4777994840e851e24c4","git_blob":"1772660dd1a121ccdf9e320997f5fe8b95746c31"},"baseline_envelope":{"bytes":2758,"sha256":"33f91bdc3f6dbe72facc1e5ed67940ce2a9a21506ce9c351ed13779366470f87","git_blob":"4daef76a14cd72cc8a36e076ee6d18875735ef45"},"provider_catalog":{"bytes":11271,"sha256":"7f422c5af852dd686ed3f7b2dad8086d0be11c846748ae4440a7ba92e00f2d36","git_blob":"550c00f9536c5fbaeb5e52aa2e93ae513b09b1cb"},"first_failure":{"bytes":9473,"sha256":"bb51cd9deb5f0eb0cb74ef44a30966d46666c6b4f32bf9d1173e85037d0e7105","git_blob":"1aca3b7415c055666abbe1e2aebf8706ecc654ff"},"latest_failure":{"bytes":7282,"sha256":"5fddcf3cc05e81a6f8c95475a685e9ea8472e8b1858a6d4fc214bf3f3dc72242","git_blob":"1c7b9a205a0c4a66fdd8b68558cde43527e604bf"},"controller":{"bytes":20459,"sha256":"664a2a2bba88afe79672d429e8078f47dbc7d96dfe414d188c00b1d7d880b1fd","git_blob":"098e7bc4b87e561463b1b89d847df9822262f8e7"},"capture":{"bytes":4334,"sha256":"15380f4f53d7ebc2a056c4387577a8b362eb5624c5b248f395cf4ba47111a59b","git_blob":"9272cdf646fbea257a3fc087d69cda17bfc14ba6"}}''')
REPOSITORY = "taco-jpg/p196-algorithm"
COMMIT = "aa3c3654f4405878a587b54bfeaa51f9c35f9c54"
CHECKPOINT_PATH = "research/checkpoints/manager365/checkpoint251/runtime"
PRINCIPAL = 949

class DataError(Exception):
    pass

def require(condition, code):
    if not condition:
        raise DataError(code)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def file_identity(path):
    require(Path(path).is_file(), "REGULAR_INPUT_FILE_REQUIRED")
    with Path(path).open("rb") as stream:
        size = os.fstat(stream.fileno()).st_size
        a = hashlib.sha256()
        b = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
        count = 0
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(chunk)
            a.update(chunk)
            b.update(chunk)
    require(count == size, "FILE_CHANGED_DURING_READ")
    return {"bytes": count, "sha256": a.hexdigest(), "git_blob": b.hexdigest()}

def match(got, want):
    require(got["bytes"] == want["bytes"] and got["sha256"] == want["sha256"],
            "BYTE_OR_SHA256_MISMATCH")
    pin = want.get("git_blob", want.get("git_blob_sha1"))
    if pin is not None:
        require(got["git_blob"] == pin, "GIT_BLOB_MISMATCH")
    return got

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")

def read_limited(path, limit):
    with Path(path).open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, "LOCAL_INPUT_EXCEEDS_EXPECTED_SIZE")
    return data

def module_path(module, extension):
    require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None,
            "INVALID_MODULE_NAME")
    require(extension in ("lean", "olean", "ilean"), "INVALID_EXTENSION")
    return Path(*module.split(".")).with_suffix("." + extension)

def decode_bounded(encoded, expected, wrapper):
    packed = base64.b64decode(encoded, validate=True)
    decoder = zlib.decompressobj(wrapper)
    raw = decoder.decompress(packed, expected["bytes"] + 1)
    require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
            "COMPRESSED_STREAM_NOT_EXACT")
    match(identity(raw), expected)
    return raw, identity(packed)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Reader:
    def __init__(self, args):
        self.args = args
        self.cache = {}
        self.provenance = {}
        self.opener = urllib.request.build_opener(NoRedirect())
        self.token = None
        if args.fetch_git_blobs or args.fetch_palindrome_artifact:
            require(re.fullmatch(r"[A-Z][A-Z0-9_]*_READ_TOKEN", args.read_token_env)
                    is not None, "INVALID_READ_TOKEN_ENV_NAME")
            self.token = os.environ.get(args.read_token_env)
            if self.token is not None:
                require("\n" not in self.token and "\r" not in self.token,
                        "INVALID_READ_TOKEN_VALUE")

    def response(self, url, authenticated):
        parsed = urllib.parse.urlsplit(url)
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username
                and not parsed.password and not parsed.fragment,
                "UNSAFE_DOWNLOAD_URL")
        headers = {"User-Agent": "P196-pinned-data-materializer"}
        if authenticated:
            require(parsed.netloc == "api.github.com", "AUTHENTICATED_HOST_NOT_API")
            require(parsed.path.startswith("/repos/" + REPOSITORY + "/"),
                    "AUTHENTICATED_PATH_NOT_SELECTED_REPOSITORY")
            require(not parsed.query, "AUTHENTICATED_API_QUERY_REJECTED")
            if self.token:
                headers["Authorization"] = "Bearer " + self.token
        try:
            return self.opener.open(urllib.request.Request(url, headers=headers), timeout=60)
        except urllib.error.HTTPError as error:
            return error
        except Exception as error:
            raise DataError("DOWNLOAD_TRANSPORT_FAILURE_" + type(error).__name__) from None

    def api_json(self, suffix, limit):
        url = "https://api.github.com/repos/" + REPOSITORY + suffix
        response = self.response(url, True)
        try:
            require(response.code == 200, "API_STATUS_" + str(response.code))
            data = response.read(limit + 1)
            require(len(data) <= limit, "API_RESPONSE_TOO_LARGE")
            return json.loads(data)
        finally:
            response.close()

    def blob(self, expected):
        pin = expected.get("git_blob", expected.get("git_blob_sha1"))
        require(re.fullmatch(r"[0-9a-f]{40}", pin or "") is not None, "INVALID_BLOB_PIN")
        if pin in self.cache:
            match(identity(self.cache[pin]), expected)
            return self.cache[pin]
        local = Path(self.args.blob_dir) / pin if self.args.blob_dir else None
        if local is not None and local.exists():
            raw = read_limited(local, expected["bytes"])
            origin = {"kind": "EXISTING_EXACT_LOCAL_BLOB", "path": str(local.resolve())}
        else:
            require(self.args.fetch_git_blobs, "MISSING_PINNED_BLOB_" + pin)
            record = self.api_json("/git/blobs/" + pin, expected["bytes"] * 2 + 65536)
            require(record.get("sha") == pin and record.get("encoding") == "base64",
                    "GIT_API_RECORD_MISMATCH")
            raw = base64.b64decode("".join(record["content"].split()), validate=True)
            origin = {"kind": "EXACT_IMMUTABLE_GIT_BLOB", "repository": REPOSITORY,
                      "git_blob": pin}
        match(identity(raw), expected)
        self.cache[pin] = raw
        self.provenance[pin] = origin
        return raw

    def artifact(self, route, destination):
        transport = route["transport"]
        want = {"bytes": transport["archive_bytes"], "sha256": transport["archive_sha256"]}
        if self.args.palindrome_zip:
            archive = Path(self.args.palindrome_zip).resolve(strict=True)
            got = match(file_identity(archive), want)
            return archive, {"kind": "EXISTING_ORIGINAL_ARCHIVE", "path": str(archive),
                             "identity": got}
        require(self.args.fetch_palindrome_artifact, "MISSING_ORIGINAL_PALINDROME_ARCHIVE")
        require(bool(self.token), "CALLER_READ_TOKEN_REQUIRED_FOR_ARTIFACT")
        aid, run = transport["artifact_id"], transport["run_id"]
        require(aid == 17791409213 and run == 51645671927, "ARTIFACT_SCOPE_MISMATCH")
        meta = self.api_json("/actions/artifacts/" + str(aid), 65536)
        require(meta.get("id") == aid and meta.get("expired") is False
                and meta.get("workflow_run", {}).get("id") == run
                and meta.get("size_in_bytes") == want["bytes"], "ARTIFACT_METADATA_MISMATCH")
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(aid) + "/zip"
        response = self.response(url, True)
        hops = 0
        while response.code in (301, 302, 303, 307, 308):
            location = response.headers.get("Location")
            response.close()
            require(location is not None and hops < 3, "ARTIFACT_REDIRECT_LIMIT")
            url = urllib.parse.urljoin(url, location)
            host = urllib.parse.urlsplit(url).hostname or ""
            allowed = (host.endswith(".blob.core.windows.net")
                       or host.endswith(".githubusercontent.com")
                       or host == "githubusercontent.com")
            require(allowed, "UNAPPROVED_ARTIFACT_STORAGE_HOST")
            # Every redirected request is explicitly unauthenticated, even on a later hop.
            response = self.response(url, False)
            hops += 1
        try:
            require(response.code == 200, "ARTIFACT_DOWNLOAD_STATUS_" + str(response.code))
            with destination.open("xb") as stream:
                os.chmod(destination, 0o600)
                count = 0
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= want["bytes"], "ARTIFACT_DOWNLOAD_TOO_LARGE")
                    stream.write(chunk)
                stream.flush()
                os.fsync(stream.fileno())
        finally:
            response.close()
        got = match(file_identity(destination), want)
        return destination, {"kind": "ORIGINAL_ARTIFACT_SINGLE_DOWNLOAD",
                             "artifact_id": aid, "run_id": run,
                             "identity": got,
                             "signed_urls_recorded": False, "tokens_recorded": False}

class Writer:
    def __init__(self, base):
        self.base = base
        require(not os.path.lexists(base), "DESTINATION_BASE_ALREADY_EXISTS")
        base.mkdir(mode=0o700)

    def put(self, relative, raw, expected=None, mode=0o600):
        relative = Path(relative)
        require(not relative.is_absolute() and ".." not in relative.parts,
                "UNSAFE_DESTINATION_PATH")
        path = self.base / relative
        require(not any(p.is_symlink() for p in [path, *path.parents]
                        if p == self.base or self.base in p.parents),
                "DESTINATION_SYMLINK_REJECTED")
        path.parent.mkdir(parents=True, exist_ok=True)
        computed = identity(raw)
        if expected is not None:
            match(computed, expected)
        if path.exists():
            match(file_identity(path), computed)
        else:
            with path.open("xb") as stream:
                os.chmod(path, mode)
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
        got = file_identity(path)
        match(got, computed)
        return {"path": str(path), **got, "mode": stat.S_IMODE(path.stat().st_mode)}

    def document(self, relative, value):
        return self.put(relative, json_bytes(value))

def zip_member(archive, route):
    name = route["transport"]["member"]
    require(name == "lean/P196/Agent104P620Witness/PalindromeBridge.olean",
            "ZIP_MEMBER_SCOPE_MISMATCH")
    require(not name.startswith("/") and ".." not in Path(name).parts,
            "UNSAFE_ZIP_MEMBER")
    with zipfile.ZipFile(archive) as bundle:
        matches = [info for info in bundle.infolist() if info.filename == name]
        require(len(matches) == 1, "MISSING_OR_DUPLICATE_ZIP_MEMBER")
        info = matches[0]
        require(not info.is_dir() and not (info.flag_bits & 1)
                and not stat.S_ISLNK(info.external_attr >> 16), "UNSAFE_ZIP_MEMBER_TYPE")
        require(info.file_size == route["expected"]["bytes"], "ZIP_MEMBER_SIZE_MISMATCH")
        with bundle.open(info) as stream:
            raw = stream.read(route["expected"]["bytes"] + 1)
        match(identity(raw), route["expected"])
        return raw

def main(args):
    started = time.monotonic()
    reader = Reader(args)
    originals = {name: reader.blob(pin) for name, pin in PINS.items()}
    docs = {name: json.loads(raw) for name, raw in originals.items()
            if name not in ("controller", "capture")}
    manifest, carrier = docs["manifest"], docs["carrier"]
    handoff, old_input = docs["handoff"], docs["baseline_input"]
    first, latest = docs["first_failure"], docs["latest_failure"]
    require(manifest["activation_enabled"] is False and handoff["authorized"] is False,
            "PINNED_HANDOFF_NOT_DISABLED")
    require(manifest["principal"] == {"owner": "bowen", "agentNumber": PRINCIPAL}
            and docs["baseline_plan"]["owner"] == PRINCIPAL,
            "FIXED_PRINCIPAL_BINDING_MISMATCH")
    require(manifest["selected_runner"]["git_blob"] == PINS["controller"]["git_blob"],
            "RUNNER_SELECTION_MISMATCH")
    require(manifest["provider_data_carrier"]["git_blob"] == PINS["carrier"]["git_blob"],
            "CARRIER_SELECTION_MISMATCH")
    require(manifest["reviewed_handoff"] == PINS["handoff"]["git_blob"],
            "HANDOFF_SELECTION_MISMATCH")
    match(identity(old_input["source"].encode()), manifest["target"]["source"])
    match(identity(old_input["audit"].encode()), manifest["target"]["audit"])
    require(old_input["selected"] == {
        "source": manifest["target"]["source"]["git_blob"],
        "audit": manifest["target"]["audit"]["git_blob"]}, "TARGET_SELECTION_MISMATCH")
    require(old_input["mode"] == "full" and old_input["reuse_products"] == [],
            "FAILED_PRODUCTS_MUST_NOT_BE_REUSED")
    require(old_input["arities"] == [8, 16, 28]
            and old_input["total_audit_arguments"] == 52
            and old_input["expected"] == manifest["target"]["expected_reports"],
            "FULL_AUDIT_SCOPE_MISMATCH")
    account = manifest["resource_accounting"]
    require(account == handoff["retained_accounting"], "ACCOUNTING_HANDOFF_MISMATCH")
    require(account["known_failed_native_calls"] == 2
            and account["elapsed"] == 451.2334233949996
            and account["cleanup"] == 3.2321061650000047, "HISTORICAL_CHARGE_MISMATCH")
    require(first["status"] == latest["status"] == "FAILED_OR_INCOMPLETE"
            and first["native_calls"] == latest["native_calls"] == 1
            and latest["charged_active_before"] == first["cumulative_scope_active_seconds"]
            and latest["charged_cleanup_before"] == first["cumulative_scope_cleanup_seconds"]
            and latest["cumulative_scope_active_seconds"] == account["elapsed"]
            and latest["cumulative_scope_cleanup_seconds"] == account["cleanup"],
            "ORIGINAL_FAILURE_CHAIN_MISMATCH")
    bounds = {"module_active_seconds": 1000, "module_cleanup_seconds": 10,
              "replay_seconds": 180, "sampled_group_rss_bytes": 3 * 1024**3,
              "address_space_bytes": 8 * 1024**3}
    require(account["new_cumulative_limits"] == {
        "elapsed": 1000, "cleanup": 10, "replay": 180,
        "rss_bytes": 3 * 1024**3, "AS_bytes": 8 * 1024**3},
        "CUMULATIVE_BOUND_MISMATCH")
    routes = manifest["routes"]
    historical = {(r["module"], r["extension"]): r for r in old_input["support_records"]}
    require(len(routes) == len(historical) == old_input["support_files"] == 13,
            "THIRTEEN_SUPPORTS_REQUIRED")
    require({(r["module"], r["extension"]) for r in routes} == set(historical),
            "SUPPORT_SELECTION_MISMATCH")
    for route in routes:
        old = historical[(route["module"], route["extension"])]
        match(route["expected"], old)
        require(old["destination"] == "objects/" + module_path(
            route["module"], route["extension"]).as_posix(), "ORIGINAL_PATH_MAPPING_MISMATCH")

    requested = Path(args.dest_base)
    require(requested.is_absolute(), "DESTINATION_MUST_BE_ABSOLUTE")
    base = requested.parent.resolve(strict=True) / requested.name
    require(requested.name not in ("", ".", "..") and not os.path.lexists(base),
            "NEW_DESTINATION_BASE_REQUIRED")
    roots = {"lean4": Path(args.lean_root), "checker": Path(args.checker_root)}
    for key, path in roots.items():
        require(path.is_absolute(), "RUNTIME_ORIGIN_MUST_BE_EXPLICIT_ABSOLUTE")
        roots[key] = path.resolve(strict=True)
        require(roots[key].is_dir() and not roots[key].is_relative_to(base),
                "RUNTIME_ORIGIN_MUST_EXIST_OUTSIDE_NEW_BASE")
    relative_runtime = [
        ("lean4", Path("bin/lean")),
        ("lean4", Path("lib/lean/libleanshared.so")),
        ("checker", Path(".lake/build/bin/lean4checker"))]
    runtime_pins = manifest["runtime"]["pinned_binary_records"]
    require(len(runtime_pins) == 3, "THREE_PINNED_RUNTIME_COMPONENTS_REQUIRED")
    origins = []
    for (key, relative), want in zip(relative_runtime, runtime_pins):
        path = roots[key] / relative
        got = match(file_identity(path), want)
        mode = stat.S_IMODE(path.stat().st_mode)
        if relative.name in ("lean", "lean4checker"):
            require(bool(mode & 0o111), "RUNTIME_EXECUTABLE_BIT_ABSENT")
        origins.append({"path": str(path), "resolved_path": str(path.resolve(strict=True)),
                        **got, "mode": mode})

    writer = Writer(base)
    native = base / "native"
    native.mkdir(mode=0o700)
    for name, raw in originals.items():
        writer.put("evidence/originals/" + name + ".blob", raw, PINS[name])
    providers = []
    source_graph = {}
    transports = []
    for route in routes:
        transport = route["transport"]
        kind = transport["kind"]
        if kind == "existing_Git_blob_UTF8":
            raw = reader.blob(route["expected"])
            provenance = reader.provenance[route["expected"]["git_blob"]]
        elif kind == "exact_remote_encoded_record":
            record = carrier["records"][transport["record_index"]]
            require(record["module"] == route["module"]
                    and record["extension"] == route["extension"]
                    and record["encoding"] == "base64-of-zlib",
                    "ENCODED_PROVIDER_RECORD_MISMATCH")
            match(record["decoded_identity"], route["expected"])
            encoded = record["encoded_body"].encode("ascii")
            match(identity(encoded), record["encoded_identity"])
            match(identity(encoded), transport["encoded_identity"])
            raw, compressed = decode_bounded(encoded, route["expected"], zlib.MAX_WBITS)
            provenance = {"kind": kind, "carrier": PINS["carrier"],
                          "record_index": transport["record_index"],
                          "original_carrier_git_blob": record["original_carrier_git_blob"],
                          "original_admission_git_blob": record["original_admission_git_blob"],
                          "encoded_identity": record["encoded_identity"],
                          "compressed_identity_observed": compressed}
        elif kind == "existing_base64_gzip_parts":
            parts = transport["parts"]
            require([r["order"] for r in parts] == list(range(1, 12)),
                    "FOUNDATION_PART_ORDER_MISMATCH")
            encoded = b"".join(reader.blob(part) for part in parts)
            compressed = base64.b64decode(encoded, validate=True)
            match(identity(compressed), transport["compressed_object"])
            raw, packed_identity = decode_bounded(encoded, route["expected"],
                                                   16 + zlib.MAX_WBITS)
            provenance = {"kind": kind, "original_manifest": transport["manifest"],
                          "parts": parts, "compressed_identity": packed_identity}
        elif kind == "original_GitHub_Actions_zip_member":
            folder = base / "evidence/transports"
            folder.mkdir(parents=True, exist_ok=True)
            archive, provenance = reader.artifact(route, folder / "artifact17791409213.zip")
            raw = zip_member(archive, route)
            provenance["member"] = transport["member"]
            provenance["original_context"] = transport["original_context"]
        else:
            raise DataError("UNSUPPORTED_PINNED_TRANSPORT")
        match(identity(raw), route["expected"])
        relative = Path("providers") / module_path(route["module"], route["extension"])
        got = writer.put(relative, raw, route["expected"], 0o644)
        old = historical[(route["module"], route["extension"])]
        providers.append({"module": route["module"], "extension": route["extension"],
                          "identity": got, "historical_origin": old["path"],
                          "historical_destination": route["historical_path"],
                          "future_prepare_destination": str(native / old["destination"]),
                          "transport": provenance})
        transports.append(provenance)
        if route["extension"] == "lean":
            source_graph[route["module"]] = re.findall(
                r"^import\s+(P196\.[A-Za-z0-9_.]+)\s*$", raw.decode("utf-8"), re.M)
    module = old_input["module"]
    source_graph[module] = re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)\s*$",
                                     old_input["source"], re.M)
    require(source_graph == manifest["graph"]["imports"], "SOURCE_IMPORT_GRAPH_MISMATCH")
    require(len(source_graph) == 6 and sum(map(len, source_graph.values())) == 6,
            "SOURCE_GRAPH_COUNTS_MISMATCH")

    runtime_root = base / "runtime36"
    runtime_root.mkdir()
    aliases = []
    for key, origin in roots.items():
        alias = runtime_root / key
        require(not os.path.lexists(alias), "RUNTIME_ALIAS_ALREADY_EXISTS")
        alias.symlink_to(origin, target_is_directory=True)
        require(alias.resolve(strict=True) == origin, "RUNTIME_ALIAS_TARGET_MISMATCH")
        aliases.append({"path": str(alias), "target": os.readlink(alias)})
    runtime_records = []
    for (key, relative), want, origin in zip(relative_runtime, runtime_pins, origins):
        path = runtime_root / key / relative
        got = match(file_identity(path), want)
        require(path.resolve(strict=True) == Path(origin["resolved_path"]),
                "ARGV_RUNTIME_RESOLUTION_MISMATCH")
        runtime_records.append({"path": str(path), **got})
    runtime_receipt = writer.document("mle6-native/RUNTIME_RECEIPT.json", {
        "schema": "P196_DATA_ONLY_THREE_COMPONENT_RUNTIME_RECEIPT_251",
        "records": runtime_records, "origin_records": origins, "aliases": aliases,
        "coverage": "THREE_PINNED_COMPONENTS_ONLY; standard-library tree not rescanned",
        "runtime_invocations": 0, "existing_runtime_modified": False})

    source_staged = writer.put("native/staged/SelectedSource.lean",
        old_input["source"].encode(), manifest["target"]["source"], 0o644)
    audit_staged = writer.put("native/staged/ImportedAudit.lean",
        old_input["audit"].encode(), manifest["target"]["audit"], 0o644)
    runner = writer.put("native/RUN_NATIVE.py", originals["controller"], PINS["controller"], 0o644)
    capture = writer.put("native/CAPTURE_STAGE.py", originals["capture"], PINS["capture"], 0o644)
    original_pins = {record["git_blob"] for record in PINS.values()}
    for pin, raw in reader.cache.items():
        if pin not in original_pins:
            writer.put("evidence/verified_blobs/" + pin, raw)
    selected_input = copy.deepcopy(old_input)
    selected_input.update({
        "schema": "P196_FIRST_RESET_DISABLED_PORTABLE_INPUT_251_V1",
        "status": "DISABLED_DATA_MATERIALIZED_NO_PREPARE",
        "authorized": False, "claim": {"task": None},
        "support_records": [
            {**historical[(r["module"], r["extension"])],
             "path": r["identity"]["path"]} for r in providers],
        "charged_active_before": account["elapsed"],
        "charged_cleanup_before": account["cleanup"],
        "prior_native_history": {
            "schema": "P196_FIRST_RESET_RETAINED_TWO_FAILURES_251",
            "historical_input_prior": old_input["prior_native_history"],
            "original_failed_aggregates": [PINS["first_failure"], PINS["latest_failure"]],
            "latest_failed_aggregate": latest, "known_family_native_calls": 2,
            "foreign_history": "UNKNOWN_NOT_INFERRED_ABSENT",
            "source_identical_retry_requires_new_explicit_Root_authority": True},
        "proposed_stage_runner": PINS["controller"], "prospective_bounds": bounds,
        "current_binding": {
            "target": str(native), "work_root": str(base), "task": None,
            "runtime_alias": str(runtime_root),
            "runtime_origins": {key: str(value) for key, value in roots.items()},
            "PREPARE_authorized": False, "native_authorized": False,
            "Root_DATA_authority": None, "executor_selection": None},
        "authority": {"native": False}, "PLAN": None,
        "DATA": {"authorized": False, "materialization_only": True},
        "prelaunch": None, "ACT": None, "stage_authorizations": [],
        "allocation": {"native": False}, "reuse_products": [],
        "portable_selection": {
            "manifest": PINS["manifest"], "handoff": PINS["handoff"],
            "checkpoint_commit": COMMIT, "checkpoint_path": CHECKPOINT_PATH,
            "historical_INPUT": PINS["baseline_input"],
            "required_current_bindings": manifest["required_live_bindings"],
            "future_native_authorization": False}})
    require(selected_input["source"] == old_input["source"]
            and selected_input["audit"] == old_input["audit"]
            and selected_input["accepted_provider_catalog"] == old_input["accepted_provider_catalog"],
            "SOURCE_OR_ADMISSION_METADATA_CHANGED")
    template_raw = json_bytes(selected_input)
    template = writer.put("native/INPUT.template.json", template_raw)
    inverse = writer.document("evidence/INPUT_EXACT_PREIMAGE_AND_INVERSE.json", {
        "schema": "P196_EXACT_DATA_ONLY_INPUT_PREIMAGE_251",
        "original_identity": PINS["baseline_input"],
        "original_body": originals["baseline_input"].decode("utf-8"),
        "selected_identity": identity(template_raw),
        "selected_body": template_raw.decode("utf-8"),
        "changed_top_level_fields": sorted(k for k in set(old_input) | set(selected_input)
                                         if old_input.get(k) != selected_input.get(k)),
        "inverse": "Restore the complete original_body bytes; do not synthesize from scalar fields.",
        "historical_authority_is_not_current": True})

    outputs = [native / "objects" / module_path(module, ext) for ext in ("olean", "ilean")]
    outputs += [native / "objects/ImportedAudits" / ("SelectedAudit." + ext)
                for ext in ("olean", "ilean")]
    parents = sorted(set(path.parent for path in outputs), key=str)
    for parent in parents:
        parent.mkdir(parents=True, exist_ok=True)
    absent = outputs + [native / name for name in (
        "INPUT.json", "NATIVE_PLAN.json", "NATIVE_RESULT.json", "ACTIVATION.json",
        "ACTIVATION_PUBLICATION.json", "RECOVERY_ENVELOPE.json", "attempts",
        "stage_authorizations", "stage_acknowledgements")]
    absent += [native / "sources" / module_path(module, "lean"),
               native / "audit/ImportedAudit.lean"]
    require(all(not os.path.lexists(path) for path in absent),
            "FRESH_TARGET_OR_AUTHORITY_ABSENCE_FAILED")
    require(all(Path(r["identity"]["path"]).stat().st_dev == native.stat().st_dev
                for r in providers), "PROVIDER_HARDLINK_DEVICE_MISMATCH")
    receipt = writer.document("PHYSICAL_DATA_RECEIPT.json", {
        "schema": "P196_FIRST_RESET_DISABLED_PHYSICAL_DATA_251",
        "status": "EXACT_DATA_MATERIALIZED_NO_PREPARE_OR_NATIVE",
        "destination_base": str(base), "filesystem_device": native.stat().st_dev,
        "records": providers, "support_files": 13,
        "support_bytes": sum(r["identity"]["bytes"] for r in providers),
        "dependency_graph": source_graph,
        "target_source_staged": source_staged, "audit_staged": audit_staged,
        "runner": runner, "capture": capture, "runtime_receipt": runtime_receipt,
        "input_template": template, "input_inverse": inverse,
        "preserved_acceptance_catalog": {
            "original": PINS["provider_catalog"],
            "literal_catalog": old_input["accepted_provider_catalog"]},
        "output_parents": [{"path": str(path), "device": path.stat().st_dev,
                            "mode": stat.S_IMODE(path.stat().st_mode)} for path in parents],
        "fresh_absences": [str(path) for path in absent],
        "all_fresh_absences_observed": True,
        "retained_accounting": account,
        "native_lease_or_lock_vacancy_claim": None,
        "required_current_bindings": manifest["required_live_bindings"],
        "data_elapsed_seconds": time.monotonic() - started,
        "free_bytes_at_receipt": shutil.disk_usage(base).free,
        "native_calls": 0, "PREPARE_calls": 0, "provider_proof_calls": 0,
        "mathematical_credit": 0, "native_authorized": False})
    print(json.dumps({"status": "DISABLED_DATA_ONLY_COMPLETE",
                      "receipt": receipt, "input_template": template,
                      "native_calls": 0, "PREPARE_calls": 0}), flush=True)

def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dest-base", required=True)
    parser.add_argument("--lean-root", required=True,
                        help="Explicit existing root containing bin/lean and lib/lean.")
    parser.add_argument("--checker-root", required=True,
                        help="Explicit existing root containing .lake/build/bin/lean4checker.")
    parser.add_argument("--blob-dir", help="Read-only exact blob cache, filenames are Git blob ids.")
    parser.add_argument("--palindrome-zip", help="Existing exact original artifact ZIP.")
    parser.add_argument("--fetch-git-blobs", action="store_true")
    parser.add_argument("--fetch-palindrome-artifact", action="store_true")
    parser.add_argument("--read-token-env", default="P196_READ_TOKEN")
    return parser.parse_args()

if __name__ == "__main__":
    try:
        main(arguments())
    except DataError as error:
        print(json.dumps({"status": "DATA_ONLY_FAILED", "code": str(error),
                          "native_calls": 0, "PREPARE_calls": 0,
                          "partial_file_policy": "PRESERVE_ANY_CREATED_FILES"}), file=sys.stderr)
        raise SystemExit(1)
    except Exception as error:
        # Never print exception values, tracebacks, request objects, headers or signed URLs.
        print(json.dumps({"status": "DATA_ONLY_FAILED", "code": type(error).__name__,
                          "details_suppressed": True, "native_calls": 0,
                          "PREPARE_calls": 0, "partial_file_policy": "PRESERVE_ANY_CREATED_FILES"}), file=sys.stderr)
        raise SystemExit(1)
