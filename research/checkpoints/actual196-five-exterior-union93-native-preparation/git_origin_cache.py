#!/usr/bin/env python3
"""Read pinned historical-origin bytes from a reviewed current-HEAD cache.
Original API records remain provenance; no historical commit fetch or local
Git-existence claim is made by this adapter.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, re, subprocess

CACHE_PREFIX = "research/checkpoints/actual196-five-exterior-union93-native-preparation/origin-cache"
ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 200, 48, 16
MAX_METADATA_BYTES = 8 * 1024 * 1024

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def pins(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": git_blob(data)}

def no_duplicates(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key in origin-cache evidence")
        value[key] = item
    return value

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates)

def relative(value):
    require(isinstance(value, str) and value and "\0" not in value and "\\" not in value
        and ":" not in value and "\n" not in value and "\r" not in value,
        "Invalid origin-cache relative path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and str(path) == value
        and all(part not in ("", ".", "..", ".git") for part in path.parts),
        "Noncanonical origin-cache relative path")
    return path

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], timeout=120)

def checked_text(path, expected):
    require(type(expected.get("bytes")) is int and 0 <= expected["bytes"] <= MAX_METADATA_BYTES,
        "Origin-cache metadata exceeds its cap")
    require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"],
        "Missing or wrong-sized origin-cache metadata")
    data = path.read_bytes()
    require(pins(data) == {key: expected[key] for key in ("bytes", "sha256", "git_blob")},
        "Complete origin-cache metadata pin mismatch")
    return data

class ApiOriginCache:
    def __init__(self, root, here, binding_pin, manifest_pin):
        self.root = Path(root).resolve()
        self.here = Path(here).resolve()
        binding_raw = checked_text(self.here / "ORIGIN_CACHE_BINDING.json", binding_pin)
        self.binding = parse(binding_raw)
        require(self.binding["schema"] == "p196-git-origin-cache-binding-v1"
            and self.binding["status"] == "ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING",
            "Wrong origin-cache binding schema or status")
        require(self.binding["manifest_local_file"] == "GIT_ORIGIN_CACHE_MANIFEST.json",
            "Unexpected local origin-cache manifest")
        self.snapshot_commit = self.binding["snapshot_commit"]
        self.snapshot_tree = self.binding["snapshot_tree"]
        self.snapshot_cache_tree = self.binding["snapshot_cache_tree"]
        require(all(re.fullmatch(r"[0-9a-f]{40}", value or "") is not None
            for value in (self.snapshot_commit, self.snapshot_tree, self.snapshot_cache_tree)),
            "Missing actual snapshot identities")
        require(self.binding["cache_prefix"] == CACHE_PREFIX
            and self.binding["historical_git_fetches"] == 0
            and self.binding["original_endpoint_requests"] == 0
            and self.binding["opaque_payloads_read_during_preparation"] == 0,
            "Origin-cache authority or custody changed")
        snapshot_metadata = self.binding["snapshot_actual_metadata"]
        require(snapshot_metadata["sha"] == self.snapshot_commit
            and snapshot_metadata["tree"]["sha"] == self.snapshot_tree,
            "Actual snapshot API metadata differs")
        snapshot_chain = self.binding["snapshot_cache_path_chain"]
        segments, tree = CACHE_PREFIX.split("/"), self.snapshot_tree
        require(len(snapshot_chain) == len(segments), "Incomplete published cache tree path")
        for segment, item in zip(segments, snapshot_chain):
            require(item["tree"] == tree and item["path"] == segment
                and item["type"] == "tree" and item["mode"] == "040000"
                and re.fullmatch(r"[0-9a-f]{40}", item["sha"]) is not None,
                "Published cache tree path is disconnected")
            tree = item["sha"]
        require(tree == self.snapshot_cache_tree, "Published cache subtree binding differs")
        origin = self.binding["manifest_origin"]
        require(origin["commit"] == self.snapshot_commit
            and str(relative(origin["path"])).startswith("research/checkpoints/actual196-eight-exterior-native-preparation/")
            and {key: origin[key] for key in ("bytes", "sha256", "git_blob")} == manifest_pin,
            "Published snapshot manifest identity differs")
        manifest_raw = checked_text(self.here / "GIT_ORIGIN_CACHE_MANIFEST.json", manifest_pin)
        self.manifest = parse(manifest_raw)
        require(self.manifest["schema"] == "p196-git-origin-cache-v1",
            "Wrong origin-cache manifest schema")
        self.commits = self.manifest["original_api_commits"]
        require(isinstance(self.commits, dict) and len(self.commits) == ORIGIN_COUNT,
            "Wrong original API commit set")
        for commit, record in self.commits.items():
            require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None
                and record["sha"] == commit
                and re.fullmatch(r"[0-9a-f]{40}", record["tree"]["sha"]) is not None,
                "Original API commit metadata identity differs")
        entries = self.manifest["entries"]
        require(isinstance(entries, list) and len(entries) == ADDRESS_COUNT,
            "Wrong historical read-address count")
        self.entries, self.cache_paths = {}, {}
        for entry in entries:
            commit, path = entry["original_commit"], str(relative(entry["original_path"]))
            require(commit in self.commits, "Unknown original API commit")
            key = (commit, path)
            require(key not in self.entries, "Duplicate original read address")
            expected = entry["expected"]
            require(type(expected["bytes"]) is int and expected["bytes"] >= 0
                and re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]) is not None
                and re.fullmatch(r"[0-9a-f]{40}", expected["git_blob_sha1"]) is not None
                and expected["mode"] == "100644" and expected["type"] == "blob",
                "Invalid original leaf pins")
            require(entry["content_kind"] in ("utf8", "opaque_binary"),
                "Unspecified original member representation")
            tree = self.commits[commit]["tree"]["sha"]
            require(entry["original_root_tree"] == tree, "Original root tree differs")
            chain, segments = entry["original_path_chain"], path.split("/")
            require(isinstance(chain, list) and len(chain) == len(segments),
                "Incomplete original API path chain")
            for index, (segment, item) in enumerate(zip(segments, chain)):
                require(item["parent_tree_sha"] == tree and item["path"] == segment,
                    "Original API path chain is disconnected")
                if index + 1 < len(segments):
                    require(item["type"] == "tree" and item["mode"] == "040000"
                        and re.fullmatch(r"[0-9a-f]{40}", item["sha"]) is not None,
                        "Original API intermediate is not a tree")
                    tree = item["sha"]
                else:
                    require(item["type"] == "blob" and item["mode"] == "100644"
                        and item["sha"] == expected["git_blob_sha1"]
                        and item["size"] == expected["bytes"], "Original API leaf differs")
            leaf = entry["original_leaf"]
            require(all(leaf[field] == chain[-1][field]
                for field in ("path", "mode", "type", "sha", "size")),
                "Original leaf does not match the full API path")
            cache_path = str(relative(entry["cache_path"]))
            require(cache_path == CACHE_PREFIX + "/" + commit + "/" + path
                and cache_path not in self.cache_paths, "Cache path is not the exact original-address mapping")
            self.entries[key], self.cache_paths[cache_path] = entry, entry
        require({key[0] for key in self.entries} == set(self.commits),
            "Original API metadata contains an unused or missing commit")
        require(sum(entry["content_kind"] == "opaque_binary" for entry in entries) == OPAQUE_COUNT,
            "Opaque-member count differs")
        cache_tree = git(self.root, "rev-parse", "HEAD:" + CACHE_PREFIX).decode("ascii").strip()
        require(cache_tree == self.snapshot_cache_tree,
            "Current published cache tree differs from the actual snapshot")
        actual = {}
        listing = git(self.root, "ls-tree", "-r", "-l", "-z", "--full-tree", "HEAD", "--", CACHE_PREFIX + "/")
        for item in listing.split(b"\0"):
            if not item:
                continue
            head, raw_path = item.split(b"\t", 1)
            mode, kind, blob, raw_size = head.decode("ascii").split()
            cache_path = raw_path.decode("utf-8")
            require(cache_path not in actual, "Duplicate current cache path")
            actual[cache_path] = {"mode": mode, "type": kind, "git_blob_sha1": blob,
                "bytes": int(raw_size)}
        require(set(actual) == set(self.cache_paths), "Published cache address set differs")
        for cache_path, entry in self.cache_paths.items():
            require(actual[cache_path] == {key: entry["expected"][key]
                for key in ("mode", "type", "git_blob_sha1", "bytes")},
                "Current cache Git leaf differs from the original API leaf")
        self.binding_pin, self.manifest_pin = pins(binding_raw), pins(manifest_raw)
        self.reads = []

    def commit_metadata(self, commit):
        require(commit in self.commits, "Unmapped historical commit")
        return self.commits[commit]

    def read(self, origin, maximum, reads=None):
        require(type(maximum) is int and maximum >= 0, "Invalid caller member cap")
        commit, path = origin["commit"], str(relative(origin["path"]))
        require((commit, path) in self.entries, "Unmapped historical read address")
        entry, expected = self.entries[(commit, path)], self.entries[(commit, path)]["expected"]
        selected = {"bytes": expected["bytes"], "sha256": expected["sha256"],
            "git_blob": expected["git_blob_sha1"]}
        require(type(origin["bytes"]) is int and 0 <= origin["bytes"] <= maximum,
            "Pinned historical member exceeds its unchanged caller cap")
        require({key: origin[key] for key in ("bytes", "sha256", "git_blob")} == selected,
            "Caller pins differ from the exact mapped original leaf")
        target = "HEAD:" + entry["cache_path"]
        require(git(self.root, "rev-parse", target).decode("ascii").strip() == selected["git_blob"]
            and int(git(self.root, "cat-file", "-s", target)) == selected["bytes"],
            "Current cache leaf changed before the read")
        data = git(self.root, "show", target)
        require(pins(data) == selected, "Complete cached bytes differ from the original pins")
        record = {"commit": commit, "path": path, **selected,
            "transport": {"kind": "exact-published-origin-cache",
                "snapshot_commit": self.snapshot_commit, "cache_path": entry["cache_path"],
                "read_ref": "HEAD", "historical_commit_fetched": False,
                "historical_local_git_existence_claimed": False}}
        self.reads.append(record)
        if reads is not None:
            reads.append(record)
        return data

    def summary(self):
        return {"schema": "p196-git-origin-cache-runtime-binding-v1",
            "snapshot_commit": self.snapshot_commit, "snapshot_tree": self.snapshot_tree,
            "snapshot_cache_tree": self.snapshot_cache_tree, "address_count": len(self.entries),
            "original_api_commit_count": len(self.commits), "opaque_member_count": OPAQUE_COUNT,
            "binding": self.binding_pin, "manifest": self.manifest_pin,
            "historical_git_fetches": 0, "historical_local_git_existence_claimed": False,
            "original_endpoint_requests": 0, "authority": "unchanged-original-pins-and-acceptance-records"}

def load(root, here, binding_pin, manifest_pin):
    return ApiOriginCache(root, here, binding_pin, manifest_pin)
