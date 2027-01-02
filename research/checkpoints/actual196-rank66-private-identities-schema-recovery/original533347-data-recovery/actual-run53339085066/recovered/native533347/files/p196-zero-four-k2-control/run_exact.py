#!/usr/bin/env python3
"""Exact original Lean inputs; restore accepted objects; preserve every new result."""
import base64, hashlib, json, os, pathlib, re, resource, shutil, subprocess, sys, time, urllib.request
import gzip, tarfile, zlib
REPO = "taco-jpg/p196-algorithm"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]
BASE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-durable"
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-evidence"
BASE.mkdir(parents=True, exist_ok=False)
OUT.mkdir(parents=True, exist_ok=False)
MANIFEST_FILE = pathlib.Path(sys.argv[1])
MANIFEST = json.loads(MANIFEST_FILE.read_text())
TOKEN = os.environ.get("P196_CI_TOKEN", "")
QUOTA_WAIT_SECONDS = 0.0
INPUT_CACHE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-accepted-inputs"
INPUT_CACHE.mkdir(parents=True, exist_ok=False)
CPU = min(os.sched_getaffinity(0))
CONTEXT = BASE / "context"
CONTEXT.mkdir()
STATE = {"schema": "p196-root95-ci-durable-state-v1",
         "execution_kind": "GITHUB_ACTIONS_EXACT_RUNTIME", "input_manifest": str(MANIFEST_FILE),
         "head": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
         "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
         "status": "STARTED", "targets": [], "accepted_provider_builds": 0, "accepted_provider_replays": 0}
def pin_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest()}
def pin(path):
    with pathlib.Path(path).open("rb") as stream:
        size = os.fstat(stream.fileno()).st_size
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(("blob " + str(size) + "\0").encode())
        total = 0
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            sha256.update(chunk)
            git_blob.update(chunk)
        assert total == size and os.fstat(stream.fileno()).st_size == size
    return {"bytes": total, "sha256": sha256.hexdigest(), "git_blob": git_blob.hexdigest()}
def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")
def save_state():
    write_json(OUT / "STATE.json", STATE)
def checked(data, expected):
    actual = pin_bytes(data)
    assert all(actual[k] == expected[k] for k in ["bytes", "sha256", "git_blob"]), (actual, expected)
    return actual
def _fetch_git_blob(spec, repo=REPO):
    sha = spec["git_blob"]
    assert re.fullmatch("[0-9a-f]{40}", sha)
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "P196-exact-input-recovery"}
    if repo == REPO and TOKEN:
        headers["Authorization"] = "Bearer " + TOKEN
    req = urllib.request.Request("https://api.github.com/repos/" + repo + "/git/blobs/" + sha, headers=headers)
    request_record = {"repository": repo, "git_blob": sha, "bytes": spec["bytes"], "url": req.full_url}
    write_json(OUT / "LAST_FETCH.json", request_record)
    global QUOTA_WAIT_SECONDS
    for network_attempt in range(2):
        try:
            with urllib.request.urlopen(req, timeout=120) as response:
                value = json.load(response)
            break
        except urllib.error.HTTPError as error:
            details = {**request_record, "http_status": error.code, "network_attempt": network_attempt,
                       "response_body": error.read(32768).decode("utf-8", errors="replace"),
                       "rate_limit": {k: error.headers.get(k) for k in ["X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Reset", "Retry-After"]}}
            write_json(OUT / "HTTP_FAILURE.json", details)
            reset = error.headers.get("X-RateLimit-Reset", "")
            quota = error.code in [403, 429] and error.headers.get("X-RateLimit-Remaining") == "0"
            if not (network_attempt == 0 and quota and reset.isdigit()):
                raise
            reset_deadline = int(reset) + 2
            delay = max(0, reset_deadline - time.time())
            if QUOTA_WAIT_SECONDS + delay > 3602:
                raise
            QUOTA_WAIT_SECONDS += delay
            write_json(OUT / "RATE_LIMIT_WAIT.json", {**request_record, "status": "WAIT_FOR_SERVER_RESET",
                       "observed_at": time.time(), "reset_epoch": int(reset), "retry_after_epoch": reset_deadline,
                       "total_planned_wait_seconds": QUOTA_WAIT_SECONDS, "maximum_total_wait_seconds": 3602,
                       "network_retries_per_blob": 1, "permissions_changed": False})
            print(json.dumps({"status": "WAIT_FOR_GITHUB_RATE_RESET", "seconds": delay, "git_blob": sha}), flush=True)
            wait_deadline = time.monotonic() + delay
            while time.monotonic() < wait_deadline:
                time.sleep(max(0, min(30, wait_deadline - time.monotonic())))
    assert value["sha"] == sha and value["encoding"] == "base64"
    data = base64.b64decode(value["content"], validate=False)
    checked(data, spec)
    if repo == REPO:
        cache_path = INPUT_CACHE / sha
        if os.path.lexists(cache_path):
            assert cache_path.is_file() and not cache_path.is_symlink(), str(cache_path)
            assert pin(cache_path) == pin_bytes(data)
        else:
            put(cache_path, data)
        if not hasattr(fetch_blob, "_local_table"):
            fetch_blob._local_table = {}
        row = {"path": str(cache_path), **pin_bytes(data)}
        if sha in fetch_blob._local_table:
            assert fetch_blob._local_table[sha] == row
        fetch_blob._local_table[sha] = row
    return data

# Exact existing transport decoding. No Lean/compiler/checker operation occurs here.
_TRANSPORT_PLAN = None
_TRANSPORT_ARCHIVES = set()
_TRANSPORT_INSTALLED_BYTES = 0
_TRANSPORT_ROWS = {}
_TRANSPORT_PHYSICAL = {}
_MAX_RAW_MEMBER = 16 * 1024**2
_MAX_PHYSICAL_MEMBER = 8 * 1024**2
_MAX_LOGICAL_PACKET = 16 * 1024**2

def _transport_pin(value):
    aliases = [value[k] for k in ("git_blob", "blob", "git_blob_sha1_computed") if k in value]
    assert aliases and len(set(aliases)) == 1
    result = {"bytes": value["bytes"], "sha256": value["sha256"], "git_blob": aliases[0]}
    assert type(result["bytes"]) is int and 0 <= result["bytes"] <= 256 * 1024**2
    assert re.fullmatch("[0-9a-f]{64}", result["sha256"])
    assert re.fullmatch("[0-9a-f]{40}", result["git_blob"])
    return result

def _transport_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            assert key not in result, ("duplicate JSON key", key)
            result[key] = value
        return result
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)

def _transport_cache(spec, data):
    spec = _transport_pin(spec)
    checked(data, spec)
    path = INPUT_CACHE / spec["git_blob"]
    if os.path.lexists(path):
        assert path.is_file() and not path.is_symlink(), str(path)
        assert pin(path) == spec
    else:
        put(path, data)
    path.chmod(0o444)
    if not hasattr(fetch_blob, "_local_table"):
        fetch_blob._local_table = {}
    row = {"path": str(path), **spec}
    previous = fetch_blob._local_table.get(spec["git_blob"])
    assert previous is None or previous == row
    fetch_blob._local_table[spec["git_blob"]] = row
    return data

def _transport_physical(spec):
    spec = _transport_pin(spec)
    assert spec["bytes"] <= _MAX_PHYSICAL_MEMBER
    path = INPUT_CACHE / spec["git_blob"]
    if os.path.lexists(path):
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        checked(data, spec)
    else:
        data = _fetch_git_blob(spec)
    _TRANSPORT_PHYSICAL[spec["git_blob"]] = spec
    return _transport_cache(spec, data)

def _transport_pieces(pieces, complete=None):
    assert 1 <= len(pieces) <= 64
    blocks, offset = [], 0
    for item in pieces:
        data = _transport_physical(item["pin"])
        assert item["offset"] == offset and item["bytes"] == len(data)
        offset += len(data)
        assert offset <= _MAX_LOGICAL_PACKET
        blocks.append(data)
    result = b"".join(blocks)
    if complete is not None:
        checked(result, _transport_pin(complete))
    return result

def _transport_base64(data):
    assert len(data) <= _MAX_LOGICAL_PACKET
    text = data.decode("ascii")
    compact = "".join(text.split())
    assert all(ch in " \t\r\n\v\f" or ch in
               "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=" for ch in text)
    return base64.b64decode(compact, validate=True)

def _transport_inflate(data, expected, mode):
    expected = _transport_pin(expected)
    assert expected["bytes"] <= _MAX_RAW_MEMBER
    assert mode in ("gzip", "zlib")
    decoder = zlib.decompressobj(31 if mode == "gzip" else 15)
    result = decoder.decompress(data, expected["bytes"] + 1)
    assert len(result) == expected["bytes"]
    assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
    checked(result, expected)
    return result

def _transport_rel(name):
    assert isinstance(name, str) and name and "\0" not in name and "\\" not in name
    path = pathlib.PurePosixPath(name)
    assert not path.is_absolute() and ".." not in path.parts
    assert str(path) == name.rstrip("/") and str(path) not in ("", ".")
    return path

class _TransportBoundedReader:
    def __init__(self, stream, maximum):
        self.stream, self.maximum, self.total = stream, maximum, 0
    def read(self, size=-1):
        remaining = self.maximum + 1 - self.total
        assert remaining > 0
        if size is None or size < 0:
            size = remaining
        data = self.stream.read(min(size, remaining))
        self.total += len(data)
        assert self.total <= self.maximum
        return data

def _transport_archive(key):
    if key in _TRANSPORT_ARCHIVES:
        return
    plan = _transport_plan()
    item = plan["archives"][key]
    manifest_raw = _transport_physical(item["manifest_pin"])
    inventory_raw = _transport_physical(item["inventory_pin"])
    manifest, inventory = _transport_json(manifest_raw), _transport_json(inventory_raw)
    assert manifest["format"] == "tar.gz" and manifest["commit"] == "65c04074009dfc15152cc169b9ed002d34653964"
    assert manifest["bytes"] == 30703875
    assert manifest["sha256"] == "b6ed8f7f9ac6766186b436d9ae6362ed3282622fde9e394d4dafcb79327deea5"
    assert len(manifest["parts"]) == 8
    assert manifest["max_part_bytes"] == 4194304 and manifest["max_member_bytes"] == 13922984
    assert manifest["max_decompressed_bytes"] == 134217728
    assert len(inventory) == manifest["expected_regular_members"] == 605
    assert sum(row["bytes"] for row in inventory.values()) == manifest["expected_regular_file_bytes"] == 105944620
    assert pin_bytes(inventory_raw) == {"bytes": 111032,
        "sha256": "bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a",
        "git_blob": "3f02e3eb0118670b5197d325f79217d3fb2d56c2"}
    checksum = "SHA256SUMS.json"
    assert checksum not in inventory
    all_members = {**inventory, checksum: {"bytes": len(inventory_raw), "sha256": hashlib.sha256(inventory_raw).hexdigest()}}
    selected = item["members"]
    assert 1 <= len(selected) <= 170 and checksum not in selected
    for member, spec in selected.items():
        _transport_rel(member)
        assert member in inventory
        assert spec["bytes"] == inventory[member]["bytes"] and spec["sha256"] == inventory[member]["sha256"]
        assert spec["git_blob"] in plan["raw_files"]
        assert plan["raw_files"][spec["git_blob"]]["recipe"] == {"kind": "archive_member", "archive": key, "member": member}
    original = _transport_physical(_transport_pin(manifest["original_parts_manifest"]))
    put(OUT / "input-transports" / (key + "-original-parts-manifest.json"), original)
    archive = INPUT_CACHE / (key + ".tar.gz")
    assert not os.path.lexists(archive)
    digest, offset = hashlib.sha256(), 0
    with archive.open("xb") as output:
        for index, part in enumerate(manifest["parts"]):
            assert part["index"] == index and part["offset"] == offset
            assert part["commit"] == manifest["commit"] and part["bytes"] <= manifest["max_part_bytes"]
            data = _transport_physical(part)
            output.write(data)
            digest.update(data)
            offset += len(data)
    assert offset == manifest["bytes"] and digest.hexdigest() == manifest["sha256"]
    archive.chmod(0o444)
    observed, installed = set(), []
    entries = total = selected_bytes = 0
    with archive.open("rb") as compressed, gzip.GzipFile(fileobj=compressed, mode="rb") as stream:
        bounded = _TransportBoundedReader(stream, manifest["max_decompressed_bytes"])
        with tarfile.open(fileobj=bounded, mode="r|") as tar:
            for member in tar:
                entries += 1
                assert entries <= manifest["max_archive_entries"] == 4096
                name = str(_transport_rel(member.name))
                if member.isdir():
                    assert any(path.startswith(name + "/") for path in inventory)
                    continue
                assert member.isfile() and not member.issparse()
                assert name in all_members and name not in observed
                expected = all_members[name]
                assert member.size == expected["bytes"] and member.size <= manifest["max_member_bytes"]
                source = tar.extractfile(member)
                assert source is not None
                digest, count, blocks = hashlib.sha256(), 0, []
                keep = name in selected or name == checksum
                while True:
                    block = source.read(min(1024 * 1024, expected["bytes"] + 1 - count))
                    if not block:
                        break
                    count += len(block)
                    assert count <= expected["bytes"]
                    digest.update(block)
                    if keep:
                        blocks.append(block)
                assert count == expected["bytes"] and digest.hexdigest() == expected["sha256"]
                observed.add(name)
                total += count
                if keep:
                    data = b"".join(blocks)
                    selected_bytes += len(data)
                    assert selected_bytes <= manifest["max_selected_bytes"] == 67108864
                    if name == checksum:
                        assert data == inventory_raw
                    else:
                        _transport_cache(selected[name], data)
                        installed.append(name)
        while bounded.read(1024 * 1024):
            pass
    assert observed == set(all_members) and set(installed) == set(selected)
    assert total == manifest["expected_regular_file_bytes"] + len(inventory_raw)
    _TRANSPORT_ARCHIVES.add(key)
    write_json(OUT / "input-transports" / (key + "-restoration.json"),
        {"status": "ALL_ORIGINAL_ARCHIVE_MEMBERS_HASH_VERIFIED",
         "archive_bytes": offset, "archive_sha256": manifest["sha256"], "regular_members": len(observed),
         "regular_file_bytes": total, "decompressed_bytes": bounded.total,
         "selected_member_count": len(installed), "selected_bytes_including_checksum": selected_bytes,
         "members": {name: selected[name] for name in installed},
         "accepted_provider_builds": 0, "accepted_provider_replays": 0,
         "original_actions_artifact_requests": 0})

def _transport_packet(recipe):
    if "pieces" in recipe:
        return _transport_pieces(recipe["pieces"], recipe.get("complete"))
    return _transport_physical(recipe["packet"])

def _transport_decode(recipe, expected):
    kind = recipe["kind"]
    if kind == "git":
        return _transport_physical(expected)
    if kind == "literal_utf8":
        return recipe["text"].encode("utf-8")
    if kind == "raw_base64":
        assert "pieces" in recipe and recipe.get("complete") is not None
        return _transport_base64(_transport_packet(recipe))
    if kind == "gzip_base64":
        encoded = _transport_packet(recipe)
        compressed = _transport_base64(encoded)
        if recipe.get("compressed") is not None:
            checked(compressed, _transport_pin(recipe["compressed"]))
        return _transport_inflate(compressed, expected, "gzip")
    if kind == "json_zlib":
        packet = _transport_json(_transport_packet(recipe))
        assert packet["schema"] in ("p196.native-olean-transport.v1", "p196.native-olean-recovery-transport.v1")
        assert packet["module"] == recipe["module"] and packet["role"] == "object"
        assert _transport_pin(packet["source"]) == recipe["source"]
        assert _transport_pin(packet["raw"]) == expected
        assert packet["compression"] == "zlib" and packet["encoding"] == "base64"
        encoded = packet["payload"].encode("ascii")
        checked(encoded, _transport_pin(packet["encoded"]))
        compressed = _transport_base64(encoded)
        checked(compressed, _transport_pin(packet["compressed"]))
        return _transport_inflate(compressed, expected, "zlib")
    if kind == "root95_native_zlib":
        packet = _transport_json(_transport_packet(recipe))
        assert set(packet) == {"codec", "kind", "raw", "data", "module", "source"}
        assert packet["codec"] == "zlib-base64" and packet["kind"] == "lean-olean"
        assert packet["module"] == recipe["module"]
        assert _transport_pin(packet["source"]) == recipe["source"]
        assert _transport_pin(packet["raw"]) == expected
        encoded = packet["data"].encode("ascii")
        checked(encoded, recipe["encoded"])
        return _transport_inflate(_transport_base64(encoded), expected, "zlib")
    if kind == "record_zlib":
        packet_raw = _transport_packet(recipe)
        packet = _transport_json(packet_raw)
        assert packet["schema"] == recipe["packet_schema"]
        record = packet["files"][recipe["path"]]
        assert set(record) == {"bytes", "sha256", "encoding", "data"}
        assert record["bytes"] == expected["bytes"] and record["sha256"] == expected["sha256"]
        assert record["encoding"] == "zlib+base64"
        encoded = record["data"].encode("ascii")
        checked(encoded, recipe["encoded"])
        if recipe.get("compact_record") is not None:
            compact = json.dumps(record, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            checked(compact, recipe["compact_record"])
        if recipe.get("slice_utf16") is not None:
            start, end = recipe["slice_utf16"]
            assert type(start) is int and type(end) is int and 0 <= start < end
            utf16 = packet_raw.decode("utf-8").encode("utf-16-le")
            assert 2 * end <= len(utf16)
            lexeme = utf16[2 * start:2 * end].decode("utf-16-le").encode("utf-8")
            checked(lexeme, recipe["record_lexeme"])
            assert _transport_json(lexeme) == record
        return _transport_inflate(_transport_base64(encoded), expected, "zlib")
    if kind == "archive_member":
        _transport_archive(recipe["archive"])
        path = INPUT_CACHE / expected["git_blob"]
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        checked(data, expected)
        return data
    raise AssertionError(("unrecognized exact transport", kind))

def _transport_plan():
    global _TRANSPORT_PLAN
    if _TRANSPORT_PLAN is None:
        spec = MANIFEST["input_transport_plan"]
        data = _transport_physical(spec)
        plan = _transport_json(data)
        assert plan["schema"] == "p196-existing-accepted-input-transports-v1"
        assert plan["accepted_provider_builds"] == plan["accepted_provider_replays"] == 0
        assert plan["maximum_restored_raw_bytes"] <= 176 * 1024**2
        assert len(plan["raw_files"]) <= 400
        roles = {}
        for provider in MANIFEST["providers"]:
            for role in ("source", "object"):
                expected = _transport_pin(provider[role])
                key = expected["git_blob"]
                assert key in plan["raw_files"] and plan["raw_files"][key]["pin"] == expected
                if key in roles:
                    assert roles[key] == expected
                roles[key] = expected
        assert set(plan["raw_files"]) == set(roles)
        assert sum(row["bytes"] for row in roles.values()) <= plan["maximum_restored_raw_bytes"]
        assert plan["provider_count"] == len(MANIFEST["providers"])
        _TRANSPORT_PLAN = plan
        put(OUT / "INPUT_TRANSPORT_PLAN.json", data)
    return _TRANSPORT_PLAN

def fetch_blob(spec, repo=REPO):
    global _TRANSPORT_INSTALLED_BYTES
    expected = _transport_pin(spec)
    if repo != REPO:
        return _fetch_git_blob(expected, repo)
    plan = _transport_plan()
    key = expected["git_blob"]
    row = plan["raw_files"].get(key)
    if row is None:
        auxiliaries = [MANIFEST["runtime"]["manifest"]]
        for target in MANIFEST["targets"]:
            auxiliaries.extend([target["source"], target["audit"]])
        assert any(_transport_pin(item) == expected for item in auxiliaries), key
        return _transport_physical(expected)
    assert row["pin"] == expected and expected["bytes"] <= _MAX_RAW_MEMBER
    path = INPUT_CACHE / key
    if os.path.lexists(path):
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
    else:
        data = _transport_decode(row["recipe"], expected)
    _transport_cache(expected, data)
    if key not in _TRANSPORT_ROWS:
        _TRANSPORT_INSTALLED_BYTES += len(data)
        assert _TRANSPORT_INSTALLED_BYTES <= plan["maximum_restored_raw_bytes"]
    _TRANSPORT_ROWS[key] = {"pin": expected, "recipe": row["recipe"]["kind"], "roles": row["roles"]}
    write_json(OUT / "input-transports" / "RESTORED_INPUTS.json",
        {"status": "EXACT_PINNED_INPUTS_ONLY", "restored_raw_bytes": _TRANSPORT_INSTALLED_BYTES,
         "files": _TRANSPORT_ROWS, "physical_git_blobs": _TRANSPORT_PHYSICAL,
         "accepted_provider_builds": 0, "accepted_provider_replays": 0})
    return data

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not os.path.lexists(path), str(path)
    with path.open("xb") as output:
        output.write(data)
def stage_accepted_provider(path, spec):
    assert path.is_absolute() and path.is_relative_to(CONTEXT), str(path)
    assert path.suffix in [".lean", ".olean"]
    row = fetch_blob._local_table[spec["git_blob"]]
    target = pathlib.Path(row["path"]).resolve(strict=True)
    assert target.is_file(), str(target)
    assert not target.is_relative_to(BASE) and not target.is_relative_to(OUT), str(target)
    checked(target.read_bytes(), spec)
    assert not os.path.lexists(path), str(path)
    assert path.parent.resolve() == path.parent, str(path.parent)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.symlink_to(target)
    assert path.is_symlink() and os.readlink(path) == str(target)
    checked(path.read_bytes(), spec)
    return target
def clean_env(sysroot, lean_path=None, tmp=None):
    env = {k: os.environ[k] for k in ["HOME", "USER", "LOGNAME"] if k in os.environ}
    env.update({"PATH": str(sysroot / "bin") + ":/usr/bin:/bin", "LEAN_SYSROOT": str(sysroot),
                "LC_ALL": "C", "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1"})
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    if tmp is not None:
        env["TMPDIR"] = str(tmp)
    return env
def _child_accounting_snapshot(pid, expected_start_ticks=None):
    # Read process counters only in this controller's execution namespace.
    raw = pathlib.Path("/proc") / str(pid) / "stat"
    text = raw.read_text()
    left, right = text.find("("), text.rfind(")")
    if left < 1 or right <= left or int(text[:left].strip()) != pid:
        raise ValueError("invalid child stat identity")
    fields = text[right + 1:].split()
    if len(fields) < 22:
        raise ValueError("incomplete child stat")
    start_ticks = int(fields[19])
    if expected_start_ticks is not None and start_ticks != expected_start_ticks:
        raise ValueError("child PID start-time identity changed")
    ticks = os.sysconf("SC_CLK_TCK")
    pages = os.sysconf("SC_PAGE_SIZE")
    user_ticks, system_ticks, rss_pages = int(fields[11]), int(fields[12]), int(fields[21])
    if ticks <= 0 or pages <= 0 or min(user_ticks, system_ticks, rss_pages) < 0:
        raise ValueError("invalid child accounting counters")
    return {"pid": pid, "start_ticks": start_ticks, "state": fields[0],
            "user_cpu_ticks": user_ticks, "system_cpu_ticks": system_ticks,
            "cpu_seconds": (user_ticks + system_ticks) / ticks,
            "rss_bytes": rss_pages * pages,
            "clock_ticks_per_second": ticks, "page_size_bytes": pages}

def _child_accounting_sampler(pid, dest, kind):
    # Observational sidecar; no decision here changes native acceptance.
    maximum_bytes, maximum_samples = 16384, 32
    stream, identity, setup_error = None, None, None
    written_bytes, samples = 0, 0
    observed_start = time.monotonic()
    try:
        identity = _child_accounting_snapshot(pid)["start_ticks"]
    except (OSError, ValueError) as error:
        setup_error = type(error).__name__
    try:
        stream = (dest / (kind + ".resources.jsonl")).open("xb")
    except OSError:
        pass
    def emit(value):
        nonlocal written_bytes
        if stream is None:
            return
        body = (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()
        if written_bytes + len(body) > maximum_bytes:
            return
        written_bytes += len(body)
        stream.write(body)
        stream.flush()
    try:
        emit({"schema": "p196-scoped-child-accounting-v1", "event": "start",
              "stage": kind, "pid": pid, "start_ticks": identity,
              "pid_namespace": os.readlink("/proc/self/ns/pid"),
              "interval_seconds": 30, "maximum_samples": maximum_samples,
              "maximum_bytes": maximum_bytes, "setup_error": setup_error})
    except (OSError, ValueError):
        pass
    def sample():
        nonlocal samples
        if identity is None or samples >= maximum_samples or stream is None:
            return
        try:
            snapshot = _child_accounting_snapshot(pid, identity)
            samples += 1
            emit({"event": "sample", "sample_index": samples,
                  "elapsed_seconds": time.monotonic() - observed_start, **snapshot})
        except (OSError, ValueError) as error:
            samples += 1
            try:
                emit({"event": "sample_unavailable", "sample_index": samples,
                      "pid": pid, "start_ticks": identity,
                      "elapsed_seconds": time.monotonic() - observed_start,
                      "error_type": type(error).__name__})
            except (OSError, ValueError):
                pass
    def close():
        if stream is None:
            return
        try:
            emit({"event": "sampling_closed", "pid": pid, "start_ticks": identity,
                  "samples": samples, "elapsed_seconds": time.monotonic() - observed_start})
        except (OSError, ValueError):
            pass
        finally:
            try:
                stream.close()
            except OSError:
                pass
    return sample, close

def _wait_with_child_accounting(process, argv, dest, kind, wall):
    # One original wall budget includes observation overhead; no thread/process is added.
    deadline = time.monotonic() + wall
    sample, close = _child_accounting_sampler(process.pid, dest, kind)
    try:
        while True:
            sample()
            remaining = max(0.0, deadline - time.monotonic())
            try:
                return process.wait(timeout=min(30.0, remaining))
            except subprocess.TimeoutExpired:
                if time.monotonic() >= deadline:
                    raise subprocess.TimeoutExpired(argv, wall)
    finally:
        close()

ALLOWED_AXIOMS = ALLOWED

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
        for match in check.finditer(text):
            events.append({"kind": "check", "name": canonical(match.group(1)),
                           "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}

def command(kind, argv, cwd, env, dest, memory=3 * 1024**3, wall=900):
    dest.mkdir(parents=True, exist_ok=True)
    def limits():
        os.sched_setaffinity(0, {CPU})
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
        resource.setrlimit(resource.RLIMIT_CPU, (300, 300))
    stdout = dest / (kind + ".stdout.log")
    stderr = dest / (kind + ".stderr.log")
    started = time.monotonic()
    timed_out = False
    with stdout.open("wb") as out, stderr.open("wb") as err:
        process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=out, stderr=err, preexec_fn=limits)
        write_json(dest / (kind + ".started.json"), {"command": argv, "cwd": str(cwd), "pid": process.pid,
                   "wall_start": time.time(), "cpu": CPU, "address_space_bytes": memory,
                   "cpu_seconds": 300, "wall_seconds": wall, "environment": {k: v for k, v in env.items() if k not in ["HOME", "USER", "LOGNAME"]}})
        try:
            code = _wait_with_child_accounting(process, argv, dest, kind, wall)
        except subprocess.TimeoutExpired:
            timed_out = True
            process.kill()
            code = process.wait()
    text = stdout.read_text(errors="replace") + "\n" + stderr.read_text(errors="replace")
    axioms = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        assert name not in axioms
        axioms[name] = [v.strip() for v in values.split(",") if v.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        assert name not in axioms
        axioms[name] = []
    receipt = {"kind": kind, "command": argv, "cwd": str(cwd), "returncode": code, "timed_out": timed_out,
               "elapsed_seconds": time.monotonic() - started, "stdout": pin(stdout), "stderr": pin(stderr),
               "observed_axioms": axioms, "only_permitted_axioms": all(set(v) <= ALLOWED for v in axioms.values()),
               "cpu": CPU, "address_space_limit_bytes": memory, "wall_seconds_limit": wall}
    write_json(dest / (kind + ".process.json"), receipt)
    return receipt, text
def imports(text):
    return [name for line in text.splitlines() if line.startswith("import ") for name in line[7:].split()]

def runtime():
    spec = MANIFEST["runtime"]
    assert spec["manifest"]["git_blob"] == "d392341c9f9b15cef158bac0b339345a934ddbd8"
    assert spec["manifest"]["sha256"] == "0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283"
    manifest_data = fetch_blob(spec["manifest"])
    put(OUT / "runtime" / "runtime_manifest.json", manifest_data)
    original = json.loads(manifest_data)
    assert original["official_asset_id"] == 250981932
    assert original["archive"] == spec["archive"]
    archive = BASE / original["archive"]["name"]
    request = urllib.request.Request(original["official_url"], headers={"User-Agent": "P196-exact-runtime-recovery"})
    with urllib.request.urlopen(request, timeout=180) as response, archive.open("wb") as output:
        shutil.copyfileobj(response, output, 1024 * 1024)
    archive_pin = pin(archive)
    assert archive_pin["bytes"] == spec["archive"]["bytes"]
    assert archive_pin["sha256"] == spec["archive"]["sha256"]
    sdk = BASE / "sdk"
    sdk.mkdir()
    subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(sdk)], check=True, timeout=180)
    sysroot = sdk / "lean-4.19.0-linux"
    checked_files = []
    for row in original["files"]:
        if row["type"] != "file":
            continue
        rel = row["path"]
        if not (rel.endswith(".olean") or ".so" in rel or rel == "bin/lean"):
            continue
        current = pin(sysroot / rel)
        assert current["bytes"] == row["bytes"] and current["sha256"] == row["sha256"], rel
        checked_files.append({"path": rel, **current})
    assert len(checked_files) == 1491
    for rel, sha in original["pinned_executables"].items():
        assert pin(sysroot / rel)["sha256"] == sha
    version = subprocess.run([str(sysroot / "bin/lean"), "--version"], cwd=BASE,
                             env=clean_env(sysroot), capture_output=True, check=True, timeout=30)
    assert version.stdout.decode().strip() == original["version"]
    checker_root = BASE / "lean4checker"
    checker_root.mkdir()
    for source in spec["checker_sources"]:
        put(checker_root / source["path"], fetch_blob(source, "leanprover/lean4checker"))
    build_tmp = BASE / "checker-tmp"
    build_tmp.mkdir()
    build, text = command("checker-build", [str(sysroot / "bin/lake"), "build", "lean4checker"],
                          checker_root, clean_env(sysroot, tmp=build_tmp), OUT / "runtime",
                          memory=4 * 1024**3, wall=300)
    assert build["returncode"] == 0 and not build["timed_out"], text[-4000:]
    checker = checker_root / ".lake/build/bin/lean4checker"
    checker_pin = pin(checker)
    assert checker_pin["bytes"] == spec["checker"]["bytes"]
    assert checker_pin["sha256"] == spec["checker"]["sha256"]
    assert checker_pin["sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert spec["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    write_json(OUT / "runtime" / "RUNTIME_VERIFICATION.json",
               {"status": "PASS", "execution_kind": "GITHUB_ACTIONS_EXACT_RUNTIME",
                "official_manifest": pin_bytes(manifest_data), "archive": archive_pin,
                "archive_downloaded": True, "checker_build_performed": True,
                "required_file_count": len(checked_files), "files": checked_files,
                "compiler": pin(sysroot / "bin/lean"), "checker": checker_pin,
                "checker_source_commit": spec["checker_source_commit"],
                "version": version.stdout.decode().strip(), "checker_build": build,
                "accepted_provider_builds": 0, "accepted_provider_replays": 0})
    archive.unlink()
    return sysroot, checker
def restore_providers():
    known = {}
    records = []
    modules = {row["module"] for row in MANIFEST["providers"]}
    assert len(modules) == len(MANIFEST["providers"])
    selected = [row["module"] for row in MANIFEST["targets"]]
    assert len(set(selected)) == len(selected)
    assert len({name.split(".")[-1] for name in selected}) == len(selected)
    assert modules.isdisjoint(selected), "Selected target collides with accepted provider"
    for row in MANIFEST["providers"]:
        module = row["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module)
        for role, extension in [("source", ".lean"), ("object", ".olean")]:
            path = CONTEXT / (module.replace(".", "/") + extension)
            data = fetch_blob(row[role])
            target_path = stage_accepted_provider(path, row[role])
            current = pin_bytes(data)
            known[str(path)] = current
            records.append({"module": module, "role": role, "path": str(path), **current,
                            "staging": "PINNED_ACCEPTED_SYMLINK", "resolved_input": str(target_path)})
        for name in imports((CONTEXT / (module.replace(".", "/") + ".lean")).read_text()):
            assert name in modules or name in ["Std", "Lean", "Init", "Lean.PrivateName"], (module, name)
    write_json(OUT / "PROVIDER_RESTORATION.json", {"providers": MANIFEST["providers"], "received": records,
               "accepted_provider_builds": 0, "accepted_provider_replays": 0,
               "accepted_provider_staging": "PINNED_ACCEPTED_SYMLINK", "physical_provider_copies": 0})
    return known
def check_known(known):
    assert all(pin(path) == record for path, record in known.items()), "An imported source or object changed"

def run_target(target, sysroot, checker, known):
    module = target["module"]
    assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module)
    short = module.split(".")[-1]
    dest = OUT / "targets" / short
    dest.mkdir(parents=True)
    source_data = fetch_blob(target["source"])
    audit_data = fetch_blob(target["audit"])
    queries = target["ordered_queries"]
    commands_expected = target["literal_query_commands"]
    for role, raw in [("compile", source_data), ("audit", audit_data)]:
        commands_actual = re.findall(r"(?m)^#(?:check|print axioms)\s+[^\n]+$", raw.decode("utf-8"))
        assert commands_actual == commands_expected[role], (module, role, "query input changed")
        assert all(kind in ("check", "axioms") for kind, _ in queries[role])
        assert {name for kind, name in queries[role] if kind == "axioms"} >= {
            item["name"] for item in target["endpoints"]}, (module, role, "public axiom query missing")
    source = CONTEXT / (module.replace(".", "/") + ".lean")
    obj = source.with_suffix(".olean")
    audit = CONTEXT / ("Audit" + short + ".lean")
    put(source, source_data)
    put(audit, audit_data)
    put(dest / "source.lean.txt", source_data)
    put(dest / "audit.lean.txt", audit_data)
    assert not os.path.lexists(obj)
    available = {pathlib.Path(p).relative_to(CONTEXT).with_suffix("").as_posix().replace("/", ".")
                 for p in known if p.endswith(".olean")}
    for imported in imports(source_data.decode()):
        assert imported in available or imported in ["Std", "Lean", "Init", "Lean.PrivateName"], (module, imported)
    types = {match.group(1): match.group(2)
             for match in re.finditer(r"^theorem\s+(\w+)(.*?) := by", source_data.decode(), re.M | re.S)}
    expected_names = {entry["name"] for entry in target["endpoints"]}
    assert set(types) == {name.split(".")[-1] for name in expected_names}
    for endpoint in target["endpoints"]:
        typ = types[endpoint["name"].split(".")[-1]]
        assert typ == endpoint["raw_type"], endpoint["name"]
        assert "example" + typ + " :=" in audit_data.decode(), endpoint["name"]
    tmp = BASE / ("tmp-" + short)
    tmp.mkdir()
    env = clean_env(sysroot, CONTEXT, tmp)
    commands = [
        ("compile", [str(sysroot / "bin/lean"), *FLAGS, "-o", str(obj.relative_to(CONTEXT)), str(source.relative_to(CONTEXT))]),
        ("replay", [str(checker), "-v", module]),
        ("audit", [str(sysroot / "bin/lean"), *FLAGS, audit.name])]
    source_pin, audit_pin = pin(source), pin(audit)
    write_json(dest / "INPUT.json", {"target": target, "source": source_pin, "audit": audit_pin,
               "original_provider_count": len(MANIFEST["providers"]), "current_imported_files": known,
               "compiler": pin(sysroot / "bin/lean"), "checker": pin(checker),
               "flags": FLAGS, "allowed_axioms": sorted(ALLOWED), "cpu": CPU,
               "address_space_bytes": 3 * 1024**3, "cpu_seconds": 300, "wall_seconds_per_stage": 900,
               "accepted_provider_builds": 0, "accepted_provider_replays": 0})
    result = {"module": module, "kind": target["kind"], "accepted": False, "status": "STARTED",
              "source": source_pin, "audit": audit_pin, "endpoints": target["endpoints"],
              "stages": [], "accepted_provider_builds": 0, "accepted_provider_replays": 0}
    STATE["targets"].append(result)
    save_state()
    object_pin = None
    for kind, argv in commands:
        check_known(known)
        assert pin(source) == source_pin and pin(audit) == audit_pin
        before = pin(obj) if obj.exists() else None
        assert before is None if kind == "compile" else before == object_pin
        receipt, text = command(kind, argv, CONTEXT, env, dest)
        query_result = None
        queries_ok = True
        if kind != "replay" and receipt["returncode"] == 0:
            raw_output = (dest / (kind + ".stdout.log")).read_bytes() + b"\n" + (dest / (kind + ".stderr.log")).read_bytes()
            try:
                query_result = parse_queries(raw_output, queries[kind])
            except Exception as error:
                queries_ok = False
                query_result = {"status": "REJECTED_ORDERED_QUERY_OUTPUT", "error_type": type(error).__name__, "error": str(error)}
            write_json(dest / (kind + ".queries.json"), query_result)
        after = pin(obj) if obj.exists() else None
        provider_ok = all(pin(p) == v for p, v in known.items())
        input_ok = pin(source) == source_pin and pin(audit) == audit_pin
        stage_axiom_names = {name for query_kind, name in queries.get(kind, []) if query_kind == "axioms"}
        axioms_ok = receipt["only_permitted_axioms"] and (kind == "replay" or set(receipt["observed_axioms"]) == stage_axiom_names)
        object_ok = after is not None and (kind == "compile" or after == object_pin)
        passed = receipt["returncode"] == 0 and not receipt["timed_out"] and provider_ok and input_ok and axioms_ok and object_ok
        passed = passed and queries_ok and not re.search(r"\b(?:warning|error):", text, re.I)
        receipt["ordered_query_result"] = query_result
        if kind == "replay":
            passed = passed and ("replaying " + module in text)
        receipt.update({"status": "PASS" if passed else "FAILED", "providers_unchanged": provider_ok,
                        "inputs_unchanged": input_ok, "source": source_pin, "audit": audit_pin,
                        "object_before": before, "object_after": after})
        write_json(dest / (kind + ".json"), receipt)
        result["stages"].append(receipt)
        if after is not None:
            copy = dest / "objects" / obj.relative_to(CONTEXT)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, copy)
            assert pin(copy) == after
            result["object"] = after
        print(json.dumps({"module": module, "stage": kind, "status": receipt["status"],
                          "returncode": receipt["returncode"], "seconds": receipt["elapsed_seconds"],
                          "object": after}), flush=True)
        if not passed:
            result["status"] = "FAILED"
            write_json(dest / "RESULT.json", result)
            save_state()
            return False
        object_pin = after
        write_json(dest / "RESULT.json", result)
        save_state()
    result.update({"accepted": True, "status": "COMPILE_REPLAY_FULL_AUDIT_PASS", "object": object_pin})
    if "previous_lost_object" in target:
        result["previous_lost_object"] = target["previous_lost_object"]
        result["same_raw_identity_as_observed_lost_object"] = object_pin == target["previous_lost_object"]
    known[str(source)] = source_pin
    known[str(obj)] = object_pin
    write_json(dest / "RESULT.json", result)
    save_state()
    return True
def main():
    assert MANIFEST["schema"] == "p196-root95-ci-native-input-v1"
    assert MANIFEST["execution_kind"] == "GITHUB_ACTIONS_EXACT_RUNTIME"
    assert MANIFEST["branch"] == "main"
    assert os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"]
    assert 1 <= len(MANIFEST["targets"]) <= 2
    entry = json.loads((pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-zero-four-k2-control" / "ENTRY_AUTHORITY.json").read_text())
    assert entry["status"] == "PASS_FRESH_OWNER_AND_CUMULATIVE_BUDGET"
    assert entry["head"] == os.environ["GITHUB_SHA"] and entry["run"] == os.environ["GITHUB_RUN_ID"]
    assert entry["parent_pid"] == os.getppid() and time.monotonic_ns() < entry["engine_deadline_monotonic_ns"]
    assert pin(pathlib.Path(__file__)) == entry["engine_pin"] and pin(MANIFEST_FILE) == entry["manifest_pin"]
    assert entry["target_order"] == [t["module"] for t in MANIFEST["targets"]]
    put(OUT / "MANIFEST.json", MANIFEST_FILE.read_bytes())
    put(OUT / "run_exact.py", pathlib.Path(__file__).read_bytes())
    save_state()
    try:
        sysroot, checker = runtime()
        known = restore_providers()
        for target in MANIFEST["targets"]:
            if not run_target(target, sysroot, checker, known):
                STATE["status"] = "FAILED"
                break
        else:
            STATE["status"] = "ALL_SELECTED_TARGETS_PASS"
    except Exception as error:
        STATE["status"] = "SETUP_OR_CONTROL_FAILED"
        STATE["error_type"] = type(error).__name__
        STATE["error"] = str(error)
        print(json.dumps({"status": STATE["status"], "error_type": type(error).__name__, "error": str(error)}), flush=True)
    completed = {item["module"] for item in STATE["targets"]}
    for target in MANIFEST["targets"]:
        if target["module"] not in completed:
            STATE["targets"].append({"module": target["module"], "accepted": False, "status": "NOT_RUN"})
    save_state()
    index = {path.relative_to(OUT).as_posix(): pin(path) for path in OUT.rglob("*") if path.is_file()}
    write_json(OUT / "FILE_INDEX.json", index)
    print(json.dumps({"status": STATE["status"], "targets": [{"module": t["module"], "status": t["status"],
                       "accepted": t["accepted"]} for t in STATE["targets"]]}), flush=True)
    return 0 if STATE["status"] == "ALL_SELECTED_TARGETS_PASS" else 1
if __name__ == "__main__":
    sys.exit(main())
