#!/usr/bin/env python3
"""Restore three original CP162 accepted pairs by exact bytes only.
No Lean, checker, provider build/replay, network access, or active-context writes.
Materialize index.json and its input_files under the fixed owned root first.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import zlib

INDEX_PIN = {"bytes":55585,"sha256":"8d9554d237a9a3fa965537f24b5c5301b4564c601235d785bb69d05a11896058","blob":"7a439c034a2e3146f956e30b15a0dae624384459"}
ROOT = "/workspace/library-files/p196-root114-cp162-343-provider-recovery-5c8c105226cc"
LIMITS = {"address_space_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1210, "threads": 1}
GATES = ["strict-build", "official-replay", "imported-audit"]
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def tuple_pin(p):
    return (p["bytes"], p["sha256"], p.get("blob", p.get("git_blob")))

def exact(data, expected, label):
    actual = pin(data)
    require(tuple_pin(actual) == tuple_pin(expected), "pin mismatch: " + label)
    return actual

def no_symlinks(path):
    for p in (path, *path.parents):
        require(not p.is_symlink(), "symlink rejected: " + str(p))

def inside(root, rel):
    p = PurePosixPath(rel)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts,
            "unsafe relative path: " + rel)
    target = root.joinpath(*p.parts)
    require(target.is_relative_to(root), "outside owned root: " + rel)
    no_symlinks(target)
    return target

def load_json(data):
    return json.loads(data.decode("utf-8"))

def stable_json(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

def read_exact(path, expected, label):
    no_symlinks(path)
    require(path.is_file(), "missing regular file: " + str(path))
    data = path.read_bytes()
    exact(data, expected, label)
    return data

def same(a, b):
    return tuple_pin(a) == tuple_pin(b)

def standard(m):
    return m in ("Lean", "Std") or m.startswith(("Lean.", "Std."))

def original_pairs(plan):
    rows = {}
    for name, p in plan["input_files"].items():
        m = re.search(r"/parents/(sources|lib)/(P196/.*)\.(lean|olean)$", name)
        require(m is not None, "unexpected original plan path: " + name)
        module = m[2].replace("/", ".")
        field = "source" if m[1] == "sources" else "object"
        require(field not in rows.setdefault(module, {}), "duplicate original pair field")
        rows[module][field] = p
    require(len(rows) == plan["native_parent_count"], "original parent count")
    require(all(set(r) == {"source", "object"} for r in rows.values()), "incomplete original pair")
    return rows

def decode_one(carrier, row):
    require(row["codec"] == "GZIP_BASE64_LITERAL_ONE_TERMINAL_LF", "unsupported codec")
    require(carrier.endswith(b"\n") and carrier.count(b"\n") == 1 and b"\r" not in carrier,
            "carrier must retain its one original terminal LF")
    text = carrier[:-1]
    require(re.fullmatch(rb"[A-Za-z0-9+/]+={0,2}", text) is not None, "noncanonical base64")
    encoded = base64.b64decode(text, validate=True)
    require(base64.b64encode(encoded) == text, "noncanonical base64 round trip")
    require(encoded[:2] == b"\x1f\x8b", "not gzip")
    expected_length = row["object"]["bytes"]
    d = zlib.decompressobj(16 + zlib.MAX_WBITS)
    raw = d.decompress(encoded, expected_length + 1)
    require(len(raw) == expected_length, "raw object length")
    require(d.eof and not d.unconsumed_tail and not d.unused_data,
            "truncated, trailing, concatenated, or oversized gzip stream")
    exact(raw, row["object"], row["module"] + " original object")
    return raw, pin(encoded)

def exclusive_write(path, data):
    no_symlinks(path)
    if path.exists():
        require(path.is_file() and path.read_bytes() == data, "existing file differs: " + str(path))
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    no_symlinks(path.parent)
    with path.open("xb") as out:
        out.write(data)
    require(path.read_bytes() == data, "written file readback differs: " + str(path))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=ROOT)
    args = ap.parse_args()
    root = Path(args.root)
    require(root.is_absolute() and str(root) == ROOT, "only the fixed owned recovery root is allowed")
    no_symlinks(root)
    require(root.is_dir(), "materialize the owned input directory first")
    index_bytes = read_exact(root / "index.json", INDEX_PIN, "selected recovery index")
    index = load_json(index_bytes)
    require(index["schema"] == "p196.cp162343.restore-only-index.v1", "index schema")
    require(index["destination_root"] == ROOT, "destination binding")
    require(index["scope"]["additional_pairs"] == 3 and index["scope"]["union_provider_count"] == 127,
            "fixed three-pair scope")
    files = {}
    inputs_verified = []
    for rec in index["input_files"]:
        rel = rec["relative_path"]
        require(rel not in files, "duplicate physical input path")
        data = read_exact(inside(root, rel), rec, rel)
        files[rel] = data
        inputs_verified.append({"relative_path": rel, **pin(data)})
    def body(key):
        return files[index["input_keys"][key]]
    def obj(key):
        return load_json(body(key))

    old = obj("old124")
    require(len(old["providers"]) == 124, "baseline count")
    additions = index["additional_providers"]
    require(len(additions) == 3 and len({r["module"] for r in additions}) == 3, "unique additions")
    all_rows = dict(old["providers"])
    for r in additions:
        require(r["module"] not in all_rows, "addition already belongs to old124")
        all_rows[r["module"]] = r["literal_original_record"]
    require(len(all_rows) == 127, "union count")

    def graph(root_module):
        active, seen, order = set(), set(), []
        def visit(m):
            if m in seen:
                return
            require(m in all_rows and m not in active, "missing/cyclic graph node: " + m)
            active.add(m)
            for dep in all_rows[m]["imports"]:
                if not standard(dep):
                    visit(dep)
            active.remove(m)
            seen.add(m)
            order.append(m)
        visit(root_module)
        return order

    staged = []
    pair_report = []
    source_texts = {}
    for row in additions:
        module, key = row["module"], row["key"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None, "unsafe module name")
        modpath = module.replace(".", "/")
        require(row["source"]["relative_path"] == "stage/sources/" + modpath + ".lean", "source destination")
        require(row["object"]["relative_path"] == "stage/lib/" + modpath + ".olean", "object destination")
        source = body(row["source_input_key"])
        exact(source, row["source"], module + " source")
        source_text = source.decode("utf-8")
        source_texts[key] = source_text
        imports = []
        for line in source_text.splitlines():
            if line.startswith("import "):
                imports.extend(line[7:].split())
        require(imports == row["imports"], "complete actual import binding")
        literal = row["literal_original_record"]
        require(same(literal["source"], row["source"]) and same(literal["object"], row["object"]),
                "literal original record binding")
        auth = row["original_authority"]
        result, plan = obj(auth["result_input_key"]), obj(auth["plan_input_key"])
        exact(body(auth["result_input_key"]), auth["result"], "original result")
        exact(body(auth["plan_input_key"]), auth["plan"], "original plan")
        config = obj(auth["configuration_input_key"])
        exact(body(auth["configuration_input_key"]), result["configuration"], "original configuration")
        exact(body("driver"), result["driver"], "original driver")
        require(result["status"] == "PASSED", "original result status")
        require(result["target"]["module"] == module and same(result["target"]["source"], row["source"])
                and same(result["object"], row["object"]), "original accepted source/object")
        target = next(x for x in config["targets"] if x["module"] == module)
        require(target == result["target"], "original complete config target")
        require(plan["imports"] == imports and same(plan["source"], row["source"]), "original plan target")
        require([s["name"] for s in result["stages"]] == GATES and result["proof_invocations"] == 3,
                "exact original three-gate qualification")
        require(result["provider_compilations"] == 0 and result["provider_replays"] == 0
                and result["same_object_unchanged"] and result["input_files_unchanged"]
                and result["terminal_identity_errors"] == [], "original identity/reuse results")
        for s in result["stages"]:
            require(s["status"] == "passed" and s["exit_code"] == 0 and s["wall_timeout"] is False,
                    "original gate success")
            require(s["limits"] == LIMITS, "original 1210-second limits")
            exact(body(key + "_" + s["name"] + "_log"), s["log_pin"], "original complete stage log")
        names = result["target"]["endpoints"]
        require(set(result["build_axioms"]) == set(names) == set(result["imported_axioms"]),
                "original complete endpoint maps")
        for name in names:
            a, b = result["build_axioms"][name], result["imported_axioms"][name]
            require(set(a) <= ALLOWED and a == b, "original allowed axioms / same imported map")
        require(plan["limits"] == LIMITS, "original plan limits")
        require(plan["runtime"]["compiler"]["sha256"] ==
                "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
                "original compiler identity")
        require(plan["runtime"]["checker"]["sha256"] ==
                "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
                "original checker identity")
        pairs = original_pairs(plan)
        needed = graph(module)
        require(set(pairs) == set(needed) - {module}, "minimal original parent closure")
        for m, p in pairs.items():
            require(same(p["source"], all_rows[m]["source"]) and same(p["object"], all_rows[m]["object"]),
                    "source/object parent conflict: " + m)
        carrier = body(row["carrier_input_key"])
        exact(carrier, row["carrier"], module + " physical carrier")
        raw, gzip_pin = decode_one(carrier, row)
        staged.extend([(inside(root, row["source"]["relative_path"]), source),
                       (inside(root, row["object"]["relative_path"]), raw)])
        pair_report.append({"module": module, "source_path": str(inside(root, row["source"]["relative_path"])),
                            "source": pin(source), "object_path": str(inside(root, row["object"]["relative_path"])),
                            "object": pin(raw), "physical_carrier": row["carrier"], "decoded_gzip_layer": gzip_pin,
                            "codec": row["codec"], "original_result": auth["result"], "original_plan": auth["plan"],
                            "original_gate_names": GATES, "original_limits": LIMITS,
                            "qualification": auth["qualification"], "fourth_gate_imputed": False,
                            "original_parent_count": len(pairs)})
    used = index["used_api"]["literal_header"]
    require(used in source_texts["obstruction"], "exact reused public API")
    obstruction = additions[-1]["module"]
    require(graph(obstruction) == index["minimal_obstruction_topological_order"], "frozen minimal topology")
    union = []
    seen = set()
    for module in sorted(all_rows):
        for m in graph(module):
            if m not in seen:
                seen.add(m)
                union.append(m)
    require(union == index["union_topological_order"], "frozen union topology")
    # All input identities, metadata joins, three decodes, and all destinations
    # are validated before the first output write.
    for path, data in staged:
        no_symlinks(path)
        if path.exists():
            require(path.is_file() and path.read_bytes() == data, "existing destination differs: " + str(path))
    report = {
        "schema": "p196.cp162343.exact-restoration-report.v1",
        "status": "EXACT_THREE_ORIGINAL_PAIRS_RESTORED",
        "root": str(root), "index": pin(index_bytes),
        "objects": 3, "sources": 3, "verified_paths": len(staged),
        "pairs": pair_report, "physical_inputs": inputs_verified,
        "old124_objects_read_or_written": 0, "old124_metadata_rows_reused": 124,
        "union_provider_count": 127, "minimal_obstruction_nodes": 110,
        "operations": {"carrier_decodes": 3, "new_native_actions": 0, "provider_compilations": 0,
                       "provider_replays": 0, "accepted_mathematical_proof_reviews": 0,
                       "network_requests": 0, "ref_mutations": 0},
        "historical_qualifications": index["historical_qualifications"],
        "original_gate_count": 9, "new_gate_count": 0,
        "active_context_mutations": 0
    }
    report_bytes = stable_json(report)
    report_path = inside(root, "restoration_report.json")
    if report_path.exists():
        require(report_path.read_bytes() == report_bytes, "existing report differs")
    for path, data in staged:
        exclusive_write(path, data)
        exact(path.read_bytes(), pin(data), str(path))
    exclusive_write(report_path, report_bytes)
    print(json.dumps({"status": report["status"], "objects": 3, "sources": 3,
                      "verified_paths": len(staged), "report_path": str(report_path),
                      "report": pin(report_bytes), "new_native_actions": 0}, sort_keys=True))

if __name__ == "__main__":
    main()
