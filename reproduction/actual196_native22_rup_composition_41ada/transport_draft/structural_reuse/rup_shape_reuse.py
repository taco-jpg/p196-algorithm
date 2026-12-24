#!/usr/bin/env python3
"""Group the exact saved RUP inputs by literal isomorphism; never run propagation or a solver."""
import argparse, ast, gzip, hashlib, io, json, pathlib, re

CORE_SHA = "3757402314be6d3fe6ae09742b72987ece34e4b7472f27735ca204f87e83f7b7"
ACTIONS_SHA = "ec56474d1b74891c95d03c8e26dbd74477849fc979c87b1267533b45a17ddc60"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def normalized(learned, hint_clauses, signed, sort_literals):
    variable_map, inverse = {}, []
    def clause(xs):
        out = []
        for lit in xs:
            v = abs(lit)
            if v not in variable_map:
                sign = (-1 if lit < 0 else 1) if signed else 1
                variable_map[v] = (len(inverse) + 1, sign)
                inverse.append(sign * v)
            k, sign = variable_map[v]
            out.append(k * sign * (-1 if lit < 0 else 1))
        return sorted(out, key=lambda v: (abs(v), v < 0)) if sort_literals else out
    learned_out = clause(learned)
    hints_out = [clause(c) for c in hint_clauses]
    doc = {"learned": learned_out, "hints": hints_out}
    raw = json.dumps(doc, separators=(",", ":")).encode()
    return sha(raw), doc, inverse

def save_gzip(out, name, obj):
    raw = (json.dumps(obj, separators=(",", ":")) + "\n").encode()
    stream = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as z:
        z.write(raw)
    compressed = stream.getvalue()
    path = out / (name + ".json.gz")
    need(not path.exists(), "Refusing to overwrite " + str(path))
    path.write_bytes(compressed)
    need(gzip.decompress(path.read_bytes()) == raw, "Compressed readback mismatch")
    return {"path": path.name, "raw_sha256": sha(raw), "raw_bytes": len(raw),
            "compressed_sha256": sha(compressed), "compressed_bytes": len(compressed)}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--output", type=pathlib.Path, required=True)
    args = parser.parse_args()
    root, out = args.root, args.output
    need(not out.exists(), "Use a fresh output directory")
    source = root / "local_lean/P196/FoldedDFAMonitor/Native22Refutation/CoreData.lean"
    raw = source.read_bytes()
    need(sha(raw) == CORE_SHA, "Accepted CoreData source changed")
    blocks = []
    for m in re.finditer(r"def compactBlock(\d{3}) : Std.Sat.CNF Nat := \[\n([\s\S]*?)\n\]", raw.decode()):
        xs = ast.literal_eval("[\n" + m.group(2).replace("true", "True").replace("false", "False") + "\n]")
        blocks.append((int(m.group(1)), [[(v + 1) if b else -(v + 1) for v, b in c] for c in xs]))
    blocks.sort()
    need([i for i, _ in blocks] == list(range(77)), "Initial block order changed")
    core = [c for _, cs in blocks for c in cs]
    need(len(core) == 19462, "Initial clause count changed")
    provenance = json.loads((root / "trace_source_reuse/manifest.json").read_text())
    trace_blocks = []
    for row in provenance["source_modules"]:
        p = root / row["snapshot"]
        b = p.read_bytes()
        need(sha(b) == row["sha256"] and len(b) == row["bytes"], "Accepted trace source changed")
        for m in re.finditer(r"def traceBlock(\d{3}) : List Std.Tactic.BVDecide.LRAT.IntAction := \[\n([\s\S]*?)\n\]", b.decode()):
            actions = []
            for line in m.group(2).splitlines():
                line = line.strip().rstrip(",")
                if line.startswith(".del #["):
                    actions.append({"kind": "del", "ids": ast.literal_eval(line[len(".del #"):])})
                elif line.startswith(".addRup "):
                    q = re.fullmatch(r"\.addRup (\d+) #(\[.*?\]) #(\[.*?\])", line)
                    need(q is not None, "Unknown saved RUP syntax")
                    actions.append({"kind": "rup", "id": int(q.group(1)), "clause": ast.literal_eval(q.group(2)), "hints": ast.literal_eval(q.group(3))})
                elif line.startswith(".addEmpty "):
                    q = re.fullmatch(r"\.addEmpty (\d+) #(\[.*?\])", line)
                    need(q is not None, "Unknown saved empty syntax")
                    actions.append({"kind": "empty", "id": int(q.group(1)), "clause": [], "hints": ast.literal_eval(q.group(2))})
                else:
                    raise ValueError("Unknown accepted action")
            trace_blocks.append((int(m.group(1)), actions))
    trace_blocks.sort()
    need([i for i, _ in trace_blocks] == list(range(87)), "Trace block order changed")
    actions = [a for _, xs in trace_blocks for a in xs]
    need(sha(json.dumps(actions, separators=(",", ":")).encode()) == ACTIONS_SHA, "Saved action sequence changed")
    clauses = [None] + core
    live_units = {i: c[0] for i, c in enumerate(core, 1) if len(c) == 1}
    modes = [{"signed": False, "sort": False}, {"signed": True, "sort": False}, {"signed": True, "sort": True}]
    groups = [{} for _ in modes]
    instances, extra_support = [], []
    for action in actions:
        if action["kind"] == "del":
            for i in action["ids"]:
                live_units.pop(i, None)
            continue
        sid, learned, ids = action["id"], action["clause"], action["hints"]
        need(sid == len(clauses) and all(0 < h < sid for h in ids), "Saved dependency order changed")
        hint_clauses = [clauses[h] for h in ids]
        variables = {abs(v) for c in [learned] + hint_clauses for v in c}
        missing = [i for i, lit in live_units.items() if abs(lit) in variables and i not in set(ids)]
        if missing:
            extra_support.append({"saved_id": sid, "additional_live_unit_ids": missing})
        for k, mode in enumerate(modes):
            identity, template, inverse = normalized(learned, hint_clauses, mode["signed"], mode["sort"])
            if identity not in groups[k]:
                groups[k][identity] = {"shape_sha256": identity, "representative_saved_id": sid,
                                      **template, "variables": len(inverse), "count": 0}
            groups[k][identity]["count"] += 1
            if k == 2:
                instances.append({"saved_id": sid, "shape_sha256": identity, "signed_dense_to_saved": inverse})
        clauses.append(learned)
        if len(learned) == 1:
            live_units[sid] = learned[0]
    need(len(clauses) == 31112 and len(instances) == 11649, "Learned count changed")
    need(len(groups[0]) == 4134, "Recovered variable-only census differs from the pre-interruption result")
    out.mkdir(parents=True, exist_ok=False)
    files = [
        save_gzip(out, "signed_sorted_templates", list(groups[2].values())),
        save_gzip(out, "signed_sorted_instances", instances),
        save_gzip(out, "additional_live_unit_support", extra_support),
    ]
    summary = {"schema": "p196-saved-rup-isomorphism-census-v2", "status": "STRUCTURAL_ONLY_UNFORMALIZED",
               "source_core_sha256": CORE_SHA, "normalized_actions_sha256": ACTIONS_SHA,
               "saved_actions": 11649, "initial_clauses": 19462,
               "modes": [{**mode, "unique_templates": len(groups[i])} for i, mode in enumerate(modes)],
               "additional_live_unit_cases": len(extra_support),
               "most_repeated": sorted([{"id": x["representative_saved_id"], "count": x["count"],
                                        "variables": x["variables"], "hints": len(x["hints"]),
                                        "shape_sha256": x["shape_sha256"]} for x in groups[2].values()],
                                      key=lambda x: -x["count"])[:20],
               "files": files,
               "scope": "Exact stored clause shape and renaming only; no propagation, checker, solver, new SAT query, or trajectory. Local kernel checks and semantic instance bindings remain required.",
               "full_refutation": "UNPROVED", "generator_sha256": sha(pathlib.Path(__file__).read_bytes())}
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))

if __name__ == "__main__":
    main()
