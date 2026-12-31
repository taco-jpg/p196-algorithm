#!/usr/bin/env python3
"""Disabled DATA proposal: exact 132-provider restoration, no native command."""
import base64, hashlib, json, os, re, signal, stat, sys, time, urllib.error, urllib.parse, urllib.request, zipfile, zlib
from pathlib import Path
REPO = "taco-jpg/p196-algorithm"
TASK = "p196-root949-small-z-low-r3-ancestral-boundary"
BRANCH = "ci/root949-three-four-ten-native"
ARTIFACT, ORIGINAL_RUN, ARCHIVE_BYTES = 17973092001, 52100455722, 472674181
ARCHIVE_SHA256 = "37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc"
EXPECTED_FENCE, PROVIDER_MODULES, PROVIDER_FILES = 13, 132, 264
RESTORE_CAP_SECONDS, CHUNK = 120, 1024 * 1024

class DataFailure(Exception):
    pass

def require(test, code):
    if not test:
        raise DataFailure(code)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def check(raw, expected, code):
    got = identity(raw)
    require(all(got[k] == expected[k] for k in ("bytes", "sha256", "git_blob")), code)
    return got

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "DUPLICATE_JSON_KEY")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)

def write_new(path, raw, mode=0o600):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def restore_selected(manifest, bootstrap, original_archive, budget, response, report):
    routes = manifest["provider_routes"]
    archives = manifest["restoration_archives"]
    require(len(routes) == 264 and len({r["module"] for r in routes}) == 132,
            "EXACT_PROVIDER_COUNT")
    bindings = [[r["module"], r["extension"], r["expected"]["bytes"],
                 r["expected"]["sha256"], r["expected"]["git_blob"]] for r in routes]
    require(bindings == manifest["provider_bindings"], "FIXED_PROVIDER_BINDINGS")
    seen, files, opened, archive_paths = set(), {}, {}, {"original334_actions": original_archive}
    report["restored_provider_bindings"] = []
    def safe_member(name):
        require(isinstance(name, str) and name and not name.startswith("/") and
                "\\" not in name and all(p not in ("", ".", "..") for p in name.split("/")),
                "UNSAFE_EXACT_MEMBER")
    def physical(spec):
        expected, url = spec["pin"], spec["url"]
        key = expected["git_blob"]
        if key in files:
            raw = files[key].read_bytes()
            check(raw, expected, "CACHED_PHYSICAL_IDENTITY")
            return raw
        parsed = urllib.parse.urlsplit(url)
        require(parsed.scheme == "https" and parsed.netloc == "raw.githubusercontent.com" and
                not parsed.query and not parsed.fragment and
                re.fullmatch(r"/taco-jpg/p196-algorithm/[0-9a-f]{40}/.+", parsed.path),
                "IMMUTABLE_PHYSICAL_URL_REQUIRED")
        safe_member(parsed.path[1:])
        require(type(expected["bytes"]) is int and 0 < expected["bytes"] <= 16 * CHUNK,
                "PHYSICAL_SIZE_BOUND")
        budget()
        with response(url, False) as stream:
            require(stream.status == 200, "PHYSICAL_HTTP_STATUS")
            raw = stream.read(expected["bytes"] + 1)
        budget()
        check(raw, expected, "PHYSICAL_BYTES_MISMATCH")
        path = bootstrap / "transports" / (key + ".bin")
        write_new(path, raw)
        require(path.read_bytes() == raw, "PHYSICAL_READBACK")
        files[key] = path
        return raw
    def git_source(expected):
        require(type(expected["bytes"]) is int and 0 < expected["bytes"] <= CHUNK and
                re.fullmatch(r"[0-9a-f]{40}", expected["git_blob"]), "SOURCE_BLOB_BOUND")
        url = "https://api.github.com/repos/" + REPO + "/git/blobs/" + expected["git_blob"]
        with response(url, False) as stream:
            require(stream.status == 200, "SOURCE_BLOB_HTTP_STATUS")
            encoded_json = stream.read(2 * CHUNK + 1)
        budget()
        require(len(encoded_json) <= 2 * CHUNK, "SOURCE_BLOB_RESPONSE_BOUND")
        document = unique_json(encoded_json)
        require(document["encoding"] == "base64" and document["size"] == expected["bytes"] and
                document["sha"] == expected["git_blob"], "SOURCE_BLOB_HEADER")
        raw = base64.b64decode("".join(document["content"].split()), validate=True)
        check(raw, expected, "SOURCE_BLOB_BYTES")
        write_new(bootstrap / "transports" / (expected["git_blob"] + ".source"), raw)
        return raw
    def zip_member(key, member, expected):
        safe_member(member)
        if key not in archive_paths:
            require(key in ("349", "1018"), "UNSELECTED_ARCHIVE")
            spec = archives[key]
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(physical(p) for p in spec["parts"]))
            require(len(encoded) <= 16 * CHUNK, "ACCEPTED_ZIP_ENCODING_BOUND")
            raw_zip = base64.b64decode(encoded, validate=True)
            check(raw_zip, spec["archive"], "ACCEPTED_ZIP_BYTES")
            path = bootstrap / "transports" / ("accepted" + key + ".zip")
            write_new(path, raw_zip)
            archive_paths[key] = path
        if key not in opened:
            opened[key] = zipfile.ZipFile(archive_paths[key], "r")
        handle = opened[key]
        matches = [e for e in handle.infolist() if e.filename == member]
        require(len(matches) == 1, "EXACT_ZIP_MEMBER_NOT_UNIQUE")
        entry = matches[0]
        require(not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16) and
                not (entry.flag_bits & 1) and entry.file_size == expected["bytes"],
                "UNSAFE_OR_WRONG_ZIP_MEMBER")
        with handle.open(entry, "r") as stream:
            raw = stream.read(expected["bytes"] + 1)
            require(stream.read(1) == b"", "ZIP_MEMBER_DECODE_BOUND")
        budget()
        check(raw, expected, "ZIP_MEMBER_BYTES")
        return raw
    def compressed_decode(encoded, expected, codec, encoded_pin=None, compressed_pin=None):
        require(isinstance(encoded, bytes) and len(encoded) <= 16 * CHUNK, "ENCODED_OBJECT_BOUND")
        if encoded_pin is not None:
            check(encoded, encoded_pin, "ENCODED_OBJECT_BYTES")
        compressed = base64.b64decode(encoded, validate=True)
        if compressed_pin is not None:
            check(compressed, compressed_pin, "COMPRESSED_OBJECT_BYTES")
        decoder = zlib.decompressobj(31 if codec in ("base64-gzip", "concat-base64-gzip") else 15)
        raw = decoder.decompress(compressed, expected["bytes"] + 1)
        require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
                "COMPRESSED_STREAM_BOUND")
        check(raw, expected, "DECODED_OBJECT_BYTES")
        return raw
    def historical(route, module, expected):
        parts = [physical(p) for p in route["physical"]]
        codec = route["codec"]
        if codec in ("base64-gzip", "concat-base64-gzip"):
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(parts))
        elif codec == "json-zlib-base64-file":
            require(len(parts) == 1, "JSON_FILE_CARRIER_COUNT")
            document = unique_json(parts[0])
            schema = "p196.hosted-registry-recovery.complete-prefix-capture.v1"
            if module == "P196.Actual196BSecondNongrowingRootOneGrowingRestriction":
                require(route["physical"][0]["pin"]["git_blob"] ==
                        "dbba8e0108c57c74a437e8898d70497c091f048a", "GROWING_PAIR_CARRIER")
                schema = "P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1"
            elif module == "P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness":
                require(route["physical"][0]["pin"]["git_blob"] ==
                        "9553654c349ff78db17d57e9d4faa1a5a0806240", "NONGROWING_CARRIER")
                schema = "p196.core12.unchanged-original-record-copy.v1"
            require(document["schema"] == schema, "JSON_FILE_SCHEMA")
            entry = document["files"][route["member"]]
            require(entry["encoding"] == "zlib+base64" and entry["bytes"] == expected["bytes"] and
                    entry["sha256"] == expected["sha256"], "JSON_FILE_RAW_PIN")
            require(isinstance(entry["data"], str), "JSON_FILE_DATA_TYPE")
            encoded = entry["data"].encode("ascii", errors="strict")
        elif codec == "json-zlib-base64-payload":
            require(len(parts) == 1, "JSON_PAYLOAD_CARRIER_COUNT")
            document = unique_json(parts[0])
            for key, value in (("module", module), ("role", "object"),
                               ("compression", "zlib"), ("encoding", "base64")):
                require(key not in document or document[key] == value, "JSON_PAYLOAD_HEADER")
            if module == "P196.Actual196TwoFourteenPZeroAOneObstruction":
                require(document["schema"] == "p196.native-olean-transport.v1", "JSON_PAYLOAD_SCHEMA")
            for key, selected in (("source", route["source"]), ("raw", expected),
                                  ("encoded", route.get("encoded")), ("compressed", route.get("compressed"))):
                if key in document:
                    require(isinstance(selected, dict), "JSON_EMBEDDED_PIN_MISSING")
                    item = document[key]
                    embedded_git = item.get("git_blob", item.get("git_blob_sha1"))
                    require(item["bytes"] == selected["bytes"] and
                            item["sha256"] == selected["sha256"] and
                            (embedded_git is None or embedded_git == selected["git_blob"]),
                            "JSON_EMBEDDED_PIN_MISMATCH")
            require(isinstance(document["payload"], str), "JSON_PAYLOAD_TYPE")
            encoded = document["payload"].encode("ascii", errors="strict")
        else:
            raise DataFailure("UNSELECTED_HISTORICAL_CODEC")
        if route.get("encoded_sha256") is not None:
            require(hashlib.sha256(encoded).hexdigest() == route["encoded_sha256"], "ENCODED_HASH")
        return compressed_decode(encoded, expected, codec, route.get("encoded"), route.get("compressed"))
    try:
        for row in routes:
            budget()
            module, extension, expected = row["module"], row["extension"], row["expected"]
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", module) and
                    extension in ("lean", "olean") and (module, extension) not in seen,
                    "DUPLICATE_OR_UNSAFE_PROVIDER")
            require(type(expected["bytes"]) is int and 0 < expected["bytes"] <= 16 * CHUNK,
                    "RAW_PROVIDER_BOUND")
            require(row["transport"]["kind"] == "exact_data_restored_provider", "UNSELECTED_DATA_ROUTE")
            seen.add((module, extension))
            recipe = row["transport"]["recipe"]
            kind = recipe["kind"]
            if kind == "raw_file":
                raw = physical(recipe["file"])
            elif kind == "git_utf8_blob":
                raw = git_source(recipe["pin"])
            elif kind in ("actions_zip_member", "accepted_zip_member"):
                raw = zip_member(recipe["archive"], recipe["member"], expected)
            elif kind == "historical_encoded_object":
                raw = historical(recipe, module, expected)
            elif kind == "base64_parts":
                encoded = b"".join(physical(p) for p in recipe["parts"])
                if recipe["strip_ascii_whitespace"]:
                    encoded = re.sub(rb"[ \t\r\n\f\v]", b"", encoded)
                require(len(encoded) == 4 * ((expected["bytes"] + 2) // 3), "CANONICAL_BASE64_SIZE")
                if recipe.get("encoded") is not None:
                    check(encoded, recipe["encoded"], "BASE64_PARTS_COMPLETE")
                raw = base64.b64decode(encoded, validate=True)
                require(base64.b64encode(raw) == encoded, "NONCANONICAL_BASE64")
            elif kind == "encoded_file":
                require(recipe["codec"] == "zlib-base64", "UNSELECTED_ENCODED_FILE")
                raw = compressed_decode(physical(recipe["file"]), expected, "zlib-base64",
                                        recipe.get("encoded"), recipe.get("compressed"))
            else:
                raise DataFailure("UNSELECTED_PROVIDER_RECIPE")
            observed = check(raw, expected, "ORIGINAL_PROVIDER_BYTES_MISMATCH")
            if extension == "lean":
                text = raw.decode("utf-8", errors="strict")
                require(text.encode("utf-8") == raw and
                        re.findall(r"(?m)^import\s+(\S+)\s*$", text) == manifest["provider_imports"][module],
                        "ORIGINAL_SOURCE_IMPORT_MISMATCH")
            path = bootstrap / "RESTORED_PROVIDERS" / Path(*module.split(".")).with_suffix("." + extension)
            write_new(path, raw, 0o444)
            check(path.read_bytes(), expected, "ORIGINAL_PROVIDER_READBACK")
            report["restored_provider_bindings"].append(
                [module, extension, observed["bytes"], observed["sha256"], observed["git_blob"]])
        require(report["restored_provider_bindings"] == bindings, "INCOMPLETE_PROVIDER_RESTORATION")
        report["provider_count"] = 132
        report["provider_file_count"] = 264
        report["physical_carrier_count"] = len(files)
        report["original_archive_preserved_relative"] = str(original_archive.relative_to(bootstrap))
    finally:
        for handle in opened.values():
            handle.close()

def main():
    require(len(sys.argv) == 4, "EXPECTED_MANIFEST_ACTIVATION_FRESH_ROOT")
    manifest_path, activation_path, root = map(Path, sys.argv[1:])
    root = root.resolve()
    require(root.parent == Path(os.environ["RUNNER_TEMP"]).resolve(), "ROOT_NOT_DIRECT_RUNNER_TEMP_CHILD")
    bootstrap = root.parent / (root.name + "-bootstrap")
    receipt_path = bootstrap / "PALINDROME_RESTORE.json"
    start_path = bootstrap / "PALINDROME_RESTORE_START.json"
    archive_path = bootstrap / "transports/original17973092001.zip"
    partial_path = archive_path.with_suffix(".zip.partial")
    provider_path = bootstrap / "RESTORED_PROVIDERS"
    require(not any(path.exists() for path in (receipt_path, start_path, archive_path, partial_path,
                provider_path, root / "work", root / "evidence")), "EXISTING_RESTORATION_OR_NATIVE_TARGET")
    helper_started = time.monotonic_ns()
    enclosing_raw = os.environ.get("P196_BATCH_ENCLOSING_START_NS", "")
    require(0 < len(enclosing_raw) <= 20 and enclosing_raw.isascii() and enclosing_raw.isdecimal(),
            "ENCLOSING_START_REQUIRED")
    started = int(enclosing_raw)
    require(0 < started <= helper_started, "ENCLOSING_START_NOT_PRIOR_MONOTONIC_OBSERVATION")
    report = {"schema": "P196_ROOT949_EXACT_132_PROVIDER_RESTORATION_V1",
              "status": "ENTERED_DATA_ONLY", "started_monotonic_ns": started,
              "helper_started_monotonic_ns": helper_started,
              "charge_start_scope": "WRAPPER_DURABLE_DATA_LAUNCH_INTENT",
              "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": 1,
              "head": os.environ.get("GITHUB_SHA"), "expected_provider_modules": PROVIDER_MODULES,
              "expected_provider_files": PROVIDER_FILES,
              "archive": {"artifact_id": ARTIFACT, "run_id": ORIGINAL_RUN,
                          "bytes": ARCHIVE_BYTES, "sha256": ARCHIVE_SHA256},
              "native_calls": 0, "provider_compile_replay": 0, "additional_allowance": 0,
              "token_forwarded_to_controller": False, "redirect_locations_recorded": False,
              "observations": []}
    write_new(start_path, json_bytes(report))
    token = None
    def absolute_deadline(_signum, _frame):
        raise DataFailure("DATA_RESTORE_ABSOLUTE_DEADLINE")
    signal.signal(signal.SIGALRM, absolute_deadline)
    try:
        signal.setitimer(signal.ITIMER_REAL, max(0.001, RESTORE_CAP_SECONDS - (time.monotonic_ns() - started) / 1e9))
        manifest_raw, activation_raw = manifest_path.read_bytes(), activation_path.read_bytes()
        manifest, activation = unique_json(manifest_raw), unique_json(activation_raw)
        check(manifest_raw, activation["manifest"], "MANIFEST_IDENTITY_MISMATCH")
        report["manifest"], report["activation"] = activation["manifest"], identity(activation_raw)
        check(Path(__file__).read_bytes(), manifest["palindrome_bootstrap"], "RESTORER_IDENTITY_MISMATCH")
        report["restorer"] = manifest["palindrome_bootstrap"]
        require(activation["status"] == "AUTHORIZED_ONE_NATIVE_RUN", "AUTHORIZATION_NOT_ACTIVE")
        require(os.environ.get("GITHUB_REPOSITORY") == REPO and
                os.environ.get("GITHUB_REF_NAME") == BRANCH and
                os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "WRONG_GITHUB_SCOPE")
        require(str(activation["run_id"]) == os.environ["GITHUB_RUN_ID"] and
                activation["run_attempt"] == 1 and
                activation["expected_head_sha"] == os.environ["GITHUB_SHA"], "WRONG_RUN_BINDING")
        claim = activation["live_claim"]
        require(claim["taskId"] == TASK and claim["agentNumber"] == 949 and
                claim["owner"] == "bowen" and claim["status"] == "active" and
                claim["fence"] == activation["fence"] == EXPECTED_FENCE and
                claim.get("resultEventId") is None, "WRONG_CURRENT_TASK")
        require(activation["expected_proof_stages"] == 3, "WRONG_BATCH_SCOPE")
        require(manifest["prior_controller_seconds"] == 435.41528794100003 and
                manifest["limits"]["whole_seconds"] == 284.58471205899997 and
                manifest["cumulative_controller_cap_seconds"] == 720, "WRONG_RETAINED_ALLOCATION")
        require(manifest["restoration_archives"]["original334_actions"] ==
                {"artifact_id": ARTIFACT, "run_id": ORIGINAL_RUN, "bytes": ARCHIVE_BYTES,
                 "sha256": ARCHIVE_SHA256}, "WRONG_ORIGINAL_ARTIFACT_ROUTE")
        bindings = [[r["module"], r["extension"], r["expected"]["bytes"],
                     r["expected"]["sha256"], r["expected"]["git_blob"]]
                    for r in manifest["provider_routes"]]
        require(len(bindings) == PROVIDER_FILES and
                len({r[0] for r in bindings}) == PROVIDER_MODULES and
                bindings == manifest["provider_bindings"] == activation["provider_bindings"],
                "WRONG_SELECTED_PROVIDER_BINDINGS")
        token = os.environ.get("P196_ARTIFACT_READ_TOKEN")
        require(isinstance(token, str) and token and "\n" not in token and "\r" not in token,
                "CALLER_READ_TOKEN_MISSING")
        opener = urllib.request.build_opener(NoRedirect())
        def budget():
            require((time.monotonic_ns() - started) / 1e9 < RESTORE_CAP_SECONDS, "DATA_RESTORE_WALL_LIMIT")
            require((time.monotonic_ns() - started) / 1e9 <
                    manifest["limits"]["whole_seconds"] - manifest["limits"]["reserve_seconds"],
                    "EXISTING_ALLOCATION_EXHAUSTED")
            require(time.time() * 1000 < claim["expiresAt"], "CURRENT_CLAIM_EXPIRED")
        def response(url, authenticated):
            budget()
            parsed = urllib.parse.urlsplit(url)
            require(parsed.scheme == "https" and parsed.hostname and not parsed.username and
                    not parsed.password and not parsed.fragment, "UNSAFE_REDIRECT")
            headers = {"User-Agent": "P196-Root949-Exact-Provider-Data"}
            if authenticated:
                require(parsed.netloc == "api.github.com" and
                        parsed.path.startswith("/repos/" + REPO + "/actions/artifacts/") and
                        not parsed.query, "TOKEN_TARGET_NOT_PINNED_API")
                headers["Authorization"] = "Bearer " + token
                headers["Accept"] = "application/vnd.github+json"
            else:
                host = parsed.hostname
                require(host == "api.github.com" or host == "github.com" or
                        host.endswith(".blob.core.windows.net") or
                        host.endswith(".githubusercontent.com") or host.endswith(".amazonaws.com"),
                        "UNEXPECTED_DATA_REDIRECT_HOST")
            try:
                return opener.open(urllib.request.Request(url, headers=headers),
                    timeout=min(20, max(1, RESTORE_CAP_SECONDS - (time.monotonic_ns() - started) / 1e9)))
            except urllib.error.HTTPError as error:
                return error
        api = "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT)
        with response(api, True) as stream:
            require(stream.status == 200, "ARTIFACT_METADATA_STATUS")
            raw_metadata = stream.read(65537)
        budget()
        require(len(raw_metadata) <= 65536, "ARTIFACT_METADATA_BOUND")
        metadata = unique_json(raw_metadata)
        require(metadata["id"] == ARTIFACT and metadata["size_in_bytes"] == ARCHIVE_BYTES and
                metadata["expired"] is False and metadata["workflow_run"]["id"] == ORIGINAL_RUN,
                "ORIGINAL_ARTIFACT_METADATA_MISMATCH")
        require(metadata.get("digest") in (None, "sha256:" + ARCHIVE_SHA256),
                "ORIGINAL_ARTIFACT_API_DIGEST_MISMATCH")
        report["observations"].append({"phase": "ORIGINAL_ARTIFACT_METADATA_MATCH",
            "api_digest": metadata.get("digest"), "expired": False,
            "metadata_original_identity": identity(raw_metadata)})
        archive_path.parent.mkdir(parents=True, exist_ok=True)
        url, authenticated = api + "/zip", True
        digest, count, response_stream = hashlib.sha256(), 0, None
        for redirect in range(4):
            response_stream = response(url, authenticated)
            if response_stream.status == 200:
                break
            require(response_stream.status in (301, 302, 303, 307, 308),
                    "ORIGINAL_ARTIFACT_DOWNLOAD_STATUS")
            location = response_stream.headers.get("Location")
            response_stream.close()
            require(isinstance(location, str), "ORIGINAL_ARTIFACT_REDIRECT_MISSING")
            url = urllib.parse.urljoin(url, location)
            authenticated = False
        else:
            raise DataFailure("ORIGINAL_ARTIFACT_REDIRECT_BOUND")
        with response_stream as stream, partial_path.open("xb") as output:
            while True:
                budget()
                part = stream.read(CHUNK)
                if not part:
                    break
                count += len(part)
                require(count <= ARCHIVE_BYTES, "ORIGINAL_ARCHIVE_SIZE_BOUND")
                digest.update(part)
                output.write(part)
            output.flush()
            os.fsync(output.fileno())
        budget()
        require(count == ARCHIVE_BYTES and digest.hexdigest() == ARCHIVE_SHA256,
                "ORIGINAL_ARCHIVE_IDENTITY_MISMATCH")
        partial_path.rename(archive_path)
        archive_path.chmod(0o600)
        restore_selected(manifest, bootstrap, archive_path, budget, response, report)
        budget()
        report["status"] = "RESTORED_EXACT_ORIGINAL_PROVIDERS"
    except BaseException as error:
        report["status"] = "FAILED_DATA_ONLY_NO_CONTROLLER"
        report["failure_type"] = type(error).__name__
        report["failure_code"] = str(error) if isinstance(error, DataFailure) else "EXTERNAL_ERROR_DETAILS_PRIVATE"
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        token = None
        report["ended_monotonic_ns"] = time.monotonic_ns()
        report["elapsed_seconds"] = (report["ended_monotonic_ns"] - started) / 1e9
        write_new(receipt_path, json_bytes(report))
        print(json.dumps(report, sort_keys=True), flush=True)
    return 0 if report["status"] == "RESTORED_EXACT_ORIGINAL_PROVIDERS" else 1

if __name__ == "__main__":
    sys.exit(main())
