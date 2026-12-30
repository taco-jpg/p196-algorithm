#!/usr/bin/env python3
"""Disabled DATA proposal: one exact provider restoration, no native command."""
import hashlib, json, os, signal, stat, sys, time, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO = "taco-jpg/p196-algorithm"
TASK = "p196-root949-zero-third-ancestry-eight-module-continuation"
BRANCH = "ci/root949-three-four-ten-native"
ARTIFACT, ORIGINAL_RUN, ARCHIVE_BYTES = 17791409213, 51645671927, 24217736
ARCHIVE_SHA256 = "700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a"
MEMBER = "lean/P196/Agent104P620Witness/PalindromeBridge.olean"
PROVIDER = {"module": "P196.Agent104P620Witness.PalindromeBridge", "extension": "olean",
    "expected": {"bytes": 194472, "sha256": "9dd932cb8bd3371a40736759050e85dcc96438fbc44c34623de628d476980890",
                 "git_blob": "9020e039adf586a44ef3e9332b7177c2957fda67"}}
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
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def main():
    require(len(sys.argv) == 4, "EXPECTED_MANIFEST_ACTIVATION_FRESH_ROOT")
    manifest_path, activation_path, root = map(Path, sys.argv[1:])
    root = root.resolve()
    require(root.parent == Path(os.environ["RUNNER_TEMP"]).resolve(), "ROOT_NOT_DIRECT_RUNNER_TEMP_CHILD")
    bootstrap = root.parent / (root.name + "-bootstrap")
    receipt_path = bootstrap / "PALINDROME_RESTORE.json"
    start_path = bootstrap / "PALINDROME_RESTORE_START.json"
    archive_path = bootstrap / "transports/original17791409213.zip"
    partial_path = archive_path.with_suffix(".zip.partial")
    provider_path = bootstrap / "RESTORED_PROVIDERS/P196/Agent104P620Witness/PalindromeBridge.olean"
    require(not any(path.exists() for path in (receipt_path, start_path, archive_path, partial_path,
                provider_path, root / "work", root / "evidence")), "EXISTING_RESTORATION_OR_NATIVE_TARGET")
    helper_started = time.monotonic_ns()
    enclosing_raw = os.environ.get("P196_BATCH_ENCLOSING_START_NS", "")
    require(0 < len(enclosing_raw) <= 20 and enclosing_raw.isascii() and enclosing_raw.isdecimal(),
            "ENCLOSING_START_REQUIRED")
    started = int(enclosing_raw)
    require(0 < started <= helper_started, "ENCLOSING_START_NOT_PRIOR_MONOTONIC_OBSERVATION")
    report = {"schema": "P196_ROOT949_EXACT_PALINDROME_ARTIFACT_RESTORATION_V1",
              "status": "ENTERED_DATA_ONLY", "started_monotonic_ns": started,
              "helper_started_monotonic_ns": helper_started,
              "charge_start_scope": "WRAPPER_DURABLE_DATA_LAUNCH_INTENT",
              "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": 1,
              "head": os.environ.get("GITHUB_SHA"), "provider": PROVIDER,
              "archive": {"artifact_id": ARTIFACT, "run_id": ORIGINAL_RUN,
                          "bytes": ARCHIVE_BYTES, "sha256": ARCHIVE_SHA256, "member": MEMBER},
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
                claim["fence"] == activation["fence"], "WRONG_CURRENT_TASK")
        require(activation["expected_proof_stages"] == 12, "WRONG_BATCH_SCOPE")
        require(manifest["prior_controller_seconds"] == 290.83399704000004 and
                manifest["limits"]["whole_seconds"] == 429.16600295999996 and
                manifest["cumulative_controller_cap_seconds"] == 720, "WRONG_RETAINED_ALLOCATION")
        selected = [r for r in manifest["provider_routes"] if
                    r["module"] == PROVIDER["module"] and r["extension"] == "olean"]
        require(len(selected) == 1 and selected[0]["expected"] == PROVIDER["expected"],
                "WRONG_SELECTED_PROVIDER")
        route = selected[0]["transport"]
        require(route["kind"] == "original_GitHub_Actions_zip_member" and
                route["artifact_id"] == ARTIFACT and route["run_id"] == ORIGINAL_RUN and
                route["archive_bytes"] == ARCHIVE_BYTES and route["archive_sha256"] == ARCHIVE_SHA256 and
                route["member"] == MEMBER, "WRONG_ORIGINAL_ARTIFACT_ROUTE")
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
        with zipfile.ZipFile(archive_path) as archive:
            matches = [entry for entry in archive.infolist() if entry.filename == MEMBER]
            require(len(matches) == 1, "ORIGINAL_MEMBER_NOT_UNIQUE")
            entry = matches[0]
            require(not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16) and
                    entry.file_size == PROVIDER["expected"]["bytes"] and
                    not (entry.flag_bits & 1), "UNEXPECTED_ORIGINAL_MEMBER")
            with archive.open(entry, "r") as stream:
                payload = stream.read(PROVIDER["expected"]["bytes"] + 1)
                require(stream.read(1) == b"", "ORIGINAL_MEMBER_DECODE_BOUND")
        budget()
        observed = check(payload, PROVIDER["expected"], "ORIGINAL_PROVIDER_BYTES_MISMATCH")
        write_new(provider_path, payload, 0o444)
        require(provider_path.read_bytes() == payload, "ORIGINAL_PROVIDER_READBACK_MISMATCH")
        report["provider_identity_observed"] = observed
        report["original_archive_preserved_relative"] = str(archive_path.relative_to(bootstrap))
        report["provider_relative"] = str(provider_path.relative_to(bootstrap))
        report["status"] = "RESTORED_EXACT_ORIGINAL_PROVIDER"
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
    return 0 if report["status"] == "RESTORED_EXACT_ORIGINAL_PROVIDER" else 1

if __name__ == "__main__":
    sys.exit(main())
