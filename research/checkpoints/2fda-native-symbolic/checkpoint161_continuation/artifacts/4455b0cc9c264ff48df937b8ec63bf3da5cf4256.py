"""Restore the exact accepted parent pairs on a fresh hosted worker."""
import json, os, re, sys, traceback
from pathlib import Path
from common import ROOT, EVIDENCE, COUNTERS, checked, get_text, materialize, pin, safe_module, write_json

def main(config_path):
    config_path = Path(config_path)
    config_bytes = config_path.read_bytes()
    if os.environ.get("P196_PLAN_SHA256"):
        assert pin(config_bytes)["sha256"] == os.environ["P196_PLAN_SHA256"]
    cfg = json.loads(config_bytes)
    for name, expected in cfg["controller_pins"].items():
        checked((Path(__file__).parent / name).read_bytes(), expected, "controller:" + name)
    selection_text = get_text(cfg["parent_selection"])
    selection = json.loads(selection_text)
    rows = selection["rows"]
    assert len(rows) == cfg["parent_count"]
    assert [x["module"] for x in rows] == selection["literal_topological_order"]
    assert len(set(x["module"] for x in rows)) == len(rows)
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    (EVIDENCE / "original-parent-selection.json").write_text(selection_text)
    write_json(EVIDENCE / "frozen-plan.json", cfg)
    seen = set(); receipts = []; decodes = 0; gzip_decodes = 0
    for row in rows:
        module = row["module"]
        relative = safe_module(module)
        assert all(x in seen for x in row["imports"] if x.startswith("P196."))
        entry = {"module": module, "imports": row["imports"], "source": row["source"], "object": row["object"], "members": []}
        for kind, suffix, directory in [("source", ".lean", "sources"), ("object", ".olean", "lib")]:
            path = (ROOT / "parents" / directory / relative).with_suffix(suffix)
            expected = row[kind]
            if path.exists():
                b = checked(path.read_bytes(), expected, "reused-parent:" + module + ":" + kind)
                COUNTERS["raw_cache_reuses"] += 1
                method = "EXACT_RAW_CACHE_REUSE"
            else:
                b = materialize(row["locators"][kind], expected)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b)
                COUNTERS["fresh_raw_materializations"] += 1
                if row["locators"][kind]["kind"] != "public_git_utf8_source_blob":
                    decodes += 1
                    if row["locators"][kind]["kind"] == "existing_gzip_base64_literal_parts":
                        gzip_decodes += 1
                method = "FIRST_MATERIALIZATION_ON_THIS_WORKER"
            path.chmod(0o444)
            assert not path.stat().st_mode & 0o222
            if kind == "source":
                imports = re.findall(r"^import\s+(\S+)", b.decode("utf-8"), re.M)
                assert imports == row["imports"], (module, imports, row["imports"])
            entry["members"].append({"kind": kind, "path": str(path), "pin": pin(b), "status": method})
        receipts.append(entry); seen.add(module)
        write_json(EVIDENCE / "parent-materialization-progress.json",
                   {"status": "IN_PROGRESS", "completed": len(receipts), "rows": receipts, "counters": COUNTERS, "fresh_zlib_decodes": decodes - gzip_decodes,
                    "fresh_gzip_decodes": gzip_decodes, "fresh_compressed_decodes": decodes})
    result = {"schema": "p196.cp161.hosted-parent-materialization.v1", "status": "PASS",
              "selection": cfg["parent_selection"], "source_object_pairs": len(rows), "rows": receipts,
              "counters": dict(COUNTERS), "fresh_zlib_decodes": decodes - gzip_decodes,
              "fresh_gzip_decodes": gzip_decodes, "fresh_compressed_decodes": decodes,
              "raw_source_bytes": sum(x["source"]["bytes"] for x in rows),
              "raw_object_bytes": sum(x["object"]["bytes"] for x in rows),
              "accepted_parent_builds": 0, "accepted_parent_replays": 0, "accepted_parent_reencodings": 0}
    write_json(EVIDENCE / "parent-materialization.json", result)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write("complete=true\n")
    print(json.dumps({"parent_materialization": "PASS", "pairs": len(rows), "counters": COUNTERS,
                      "fresh_zlib_decodes": decodes - gzip_decodes, "fresh_gzip_decodes": gzip_decodes,
                      "fresh_compressed_decodes": decodes}, sort_keys=True))

if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except BaseException as e:
        EVIDENCE.mkdir(parents=True, exist_ok=True)
        write_json(EVIDENCE / "parent-materialization-failure.json",
                   {"status": "FAILED", "error": str(e), "traceback": traceback.format_exc(),
                    "counters": COUNTERS, "native_invocations": 0})
        raise
