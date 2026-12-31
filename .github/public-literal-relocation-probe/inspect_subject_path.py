"""Read-only exact source-owner and reference census for one subject relocation."""
import argparse
import hashlib
import json
from pathlib import Path
import stat
import subprocess

COMMIT = "c7c0017671be47966f284e60765d077c8077a293"
TREE = "7f2daea6520f6beb48296b1b11735d78d7a18da6"
OLD = "research/digit-arithmetic/folded-transducers/source-history/stock-four-bridge-custody/TransducerDefinitions.lean"
NEW = "research/digit-carry/folded-transducers/source-history/stock-four-bridge-custody/TransducerDefinitions.lean"
CANONICAL = "lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerDefs.lean"
BASELINE = "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean"
PAYLOAD = {"bytes": 3209, "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014",
           "git_blob": "7742b0b922e0e2de96fa9fba46253f11d211bac2"}
MAP = {"bytes": 55123794, "sha256": "582515b8654816193598f11d3854243f49d81ce924ae9e4c5f3e4c8c684c9186",
       "git_blob": "4d6ef631240fa14c08d230d0050d172d1078f41c"}
PATTERNS = ("digit-arithmetic", "TransducerDefinitions.lean", "stock-four-bridge-custody")
MAX_BLOB = 100663296
MAX_TOTAL = 2147483648


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def command(repo, argv, maximum, allowed=(0,)):
    result = subprocess.run(["git", *argv], cwd=repo, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=180, check=False)
    need(result.returncode in allowed and len(result.stdout) <= maximum
         and len(result.stderr) <= 65536, "Bounded complete Git command: " + repr(argv))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    need(command(repo, ["rev-parse", "HEAD"], 128).stdout.decode().strip() == COMMIT, "Exact commit")
    need(command(repo, ["rev-parse", "HEAD^{tree}"], 128).stdout.decode().strip() == TREE, "Exact tree")
    need(not command(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=all"], 1048576).stdout,
         "Initially clean physical checkout")
    tree_raw = command(repo, ["ls-tree", "-r", "-z", "-l", "--full-tree", COMMIT], 33554432).stdout
    entries = {}
    for item in tree_raw.split(b"\0"):
        if not item:
            continue
        left, path_raw = item.split(b"\t", 1)
        mode, kind, blob, size = left.decode("ascii").split()
        path = path_raw.decode("utf-8")
        need(path not in entries and not path.startswith("/") and "\\" not in path
             and all(p not in ("", ".", "..") for p in path.split("/")), "Unique safe tracked path")
        need(kind == "blob" and mode in ("100644", "100755"), "Regular complete tracked tree")
        entries[path] = {"mode": mode, "type": kind, "git_blob": blob, "bytes": int(size)}
    need(len(entries) == 93114 and OLD in entries and NEW not in entries, "Exact current leaf domain")
    old_subject = sorted(p for p in entries if p.startswith("research/digit-arithmetic/"))
    need(old_subject == [OLD], "Exactly one old-subject leaf")
    need(not (repo / NEW).exists(), "Destination physically absent")
    read_bytes = 0
    cache = {}

    def whole(path):
        nonlocal read_bytes
        e = entries[path]
        selected = repo / path
        info = selected.lstat()
        need(stat.S_ISREG(info.st_mode) and not selected.is_symlink()
             and info.st_size == e["bytes"] and info.st_size <= MAX_BLOB,
             "Exact bounded regular payload: " + path)
        mode = "100755" if info.st_mode & 0o111 else "100644"
        need(mode == e["mode"] and selected.resolve().is_relative_to(repo), "Exact contained mode")
        if e["git_blob"] in cache:
            prior = cache[e["git_blob"]]
            need(prior["identity"]["bytes"] == e["bytes"], "Reused exact object length")
            return prior
        need(read_bytes + e["bytes"] <= MAX_TOTAL, "Bounded unique content census")
        raw = selected.read_bytes()
        identity = pin(raw)
        need(identity["git_blob"] == e["git_blob"] and identity["bytes"] == e["bytes"],
             "Complete tracked payload binding")
        read_bytes += len(raw)
        result = {"identity": identity, "raw": raw}
        cache[e["git_blob"]] = result
        return result

    old_payload = whole(OLD)
    canonical_payload = whole(CANONICAL)
    need(old_payload["identity"] == PAYLOAD and canonical_payload["identity"] == PAYLOAD,
         "Literal inactive copy and active canonical source")
    manifest_payload = whole("docs/history/physical_migration.json")
    need(manifest_payload["identity"] == MAP, "Whole exact pre-migration map")
    manifest = json.loads(manifest_payload["raw"])
    need(manifest["schema_version"] == 1
         and manifest["base_commit"] == "517b895d18591aaa1fb7730d1e016de89cc23153", "Baseline map authority")
    expected_counts = {"moves": 17121, "edits": 9197, "new_files": 931}
    selected_owners = {OLD: [], NEW: []}
    for collection, count in expected_counts.items():
        rows = manifest[collection]
        need(isinstance(rows, list) and len(rows) == count, "Complete original row count")
        for index, row in enumerate(rows):
            for selected in selected_owners:
                if any(row.get(key) == selected for key in ("path", "old_path", "new_path")):
                    selected_owners[selected].append({"collection": collection, "index": index, "row": row})
    need(not selected_owners[OLD] and not selected_owners[NEW], "Historical copy has no prior declared owner")
    canonical_rows = [{"index": i, "row": r} for i, r in enumerate(manifest["moves"])
                      if r.get("new_path") == CANONICAL]
    need(len(canonical_rows) == 1, "Exactly one active canonical owner")
    canonical_row = canonical_rows[0]["row"]
    need(canonical_row["old_path"] == BASELINE
         and canonical_row["old_blob"] == canonical_row["new_blob"] == PAYLOAD["git_blob"]
         and canonical_row["old_mode"] == canonical_row["new_mode"] == "100644",
         "Canonical baseline owner remains literal")
    argv = ["grep", "-I", "-l", "-z", "-F"]
    for pattern in PATTERNS:
        argv.extend(("-e", pattern))
    argv.extend((COMMIT, "--", "."))
    grep = command(repo, argv, 2097152, allowed=(0, 1))
    names = []
    prefix = COMMIT + ":"
    for item in grep.stdout.split(b"\0"):
        if item:
            name = item.decode("utf-8")
            need(name.startswith(prefix), "Exact selected-commit filename prefix")
            path = name[len(prefix):]
            need(path in entries and path not in names, "Unique tracked reference owner")
            names.append(path)
    need((grep.returncode == 0) == bool(names), "Complete Git grep result semantics")
    matches = []
    for path in sorted(names):
        item = whole(path)
        hits = [p for p in PATTERNS if p.encode() in item["raw"]]
        need(hits, "Every returned complete body contains a selected pattern")
        matches.append({"path": path, "mode": entries[path]["mode"],
                        "identity": item["identity"], "patterns": hits})
    need(not command(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=all"], 1048576).stdout,
         "Whole target remains clean")
    result = {"schema": "p196.literal-transducer-layout.current-census.v1",
              "status": "PASS_READ_ONLY_CENSUS", "commit": COMMIT, "tree": TREE,
              "tracked_files": len(entries), "complete_tree_listing": pin(tree_raw),
              "old_path": OLD, "new_path": NEW, "source": PAYLOAD,
              "old_subject_leaf_count": 1, "destination_absent": True,
              "map": MAP, "complete_map_row_counts": expected_counts,
              "selected_owner_rows": selected_owners, "canonical_owner": canonical_rows[0],
              "census_argv": ["git", *argv], "complete_filename_stdout": pin(grep.stdout),
              "filename_matches": len(matches), "matching_files": matches,
              "unique_whole_payloads_read": len(cache), "unique_whole_bytes_read": read_bytes,
              "target_unchanged": True, "source_modified": False,
              "qualification": "Complete fixed-string census of Git-classified text blobs at the exact commit. Binary archives are excluded by -I and retain their historical context. Every selected text body is fully identity-bound; this report does not itself classify a live reference or authorize a content edit."}
    raw = (json.dumps(result, indent=2) + "\n").encode()
    need(len(raw) <= 2097152, "Bounded complete census record")
    need(not args.output.exists(), "Census output must be new")
    args.output.write_bytes(raw)
    print("P196_LITERAL_RELOCATION_CENSUS=" + json.dumps(result, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
