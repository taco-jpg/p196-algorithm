"""Emit literal Lean inputs from frozen prefix certificates.

The output is data, not a proof. The Lean row checker independently
recomputes every physical prefix equation over all hidden coefficients
and carries. The actual-frame descriptor gate is a separate obligation.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parent
PRODUCER = ROOT.parent / "periodic_bulk"
sys.path.insert(0, str(PRODUCER))
import periodic_native as P


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def word(value, width):
    out = [0] * width
    for j in range(width - 1, -1, -1):
        out[j] = value % 19
        value //= 19
    assert value == 0
    return out


def lit(value):
    if isinstance(value, list):
        return "[" + ",".join(lit(x) for x in value) + "]"
    return str(value)


def tree(entries):
    if not entries:
        return ".empty"
    i = len(entries) // 2
    key, value = entries[i]
    return f"(.node {key} {value} {tree(entries[:i])} {tree(entries[i+1:])})"


def write_new_or_equal(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_text() != text:
        raise RuntimeError(f"Refusing to overwrite changed generated source: {path}")
    path.write_text(text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cut", type=int, default=1)
    ap.add_argument("--depth", type=int, default=1)
    args = ap.parse_args()
    s, k = args.cut, args.depth
    assert 0 <= s < 4 and 1 <= k <= 7
    graph_path = PRODUCER / f"spatial8_head_c{s}/prefix{k}.json"
    pot_path = PRODUCER / f"spatial8_head_c{s}/potential_certificate{k}.json"
    graph = json.loads(graph_path.read_text())
    pot = json.loads(pot_path.read_text())
    assert graph["cut"] == pot["cut"] == s
    assert graph["k"] == pot["k"] == k
    assert graph["T"] == pot["T"] == 228
    assert pot["graph_sha256"] == sha(graph_path)
    assert graph["arc"]["domains"] == graph["exact"]["domains"]
    if k == 1:
        prev = [[0] for _ in range(228)]
        prev_path = None
    else:
        prev_path = PRODUCER / f"spatial8_head_c{s}/prefix{k-1}.json"
        prior = json.loads(prev_path.read_text())
        assert sha(prev_path) == pot["prior_sha256"]
        assert prior["arc"]["domains"] == prior["exact"]["domains"]
        prev = prior["arc"]["domains"]
    bulk = P.Bulk([15, 5, 3, 17, 14, 12, 16, 14], s)
    base = ROOT / "lean/P196/N228SpatialEightB/PrefixCertificates"
    row_source = [
        "import P196.N228SpatialEightB.PrefixCertificates.Check",
        f"namespace N228SpatialEightB.PrefixCertificates.Cut{s}Rows",
        "set_option Elab.async false",
        "/- Literal descriptors; correspondence with actual frames is checked separately. -/",
    ]
    for t in range(228):
        f = bulk.frame("right", t)
        vals = (lit(bulk.word(t)), f["lowIn"], lit(f["highLeft0"]),
                lit(f["targetLeft"] + bulk.word(t + 1)))
        row_source.append(f"def row{t:03} : Row := ⟨{vals[0]},{vals[1]},{vals[2]},{vals[3]}⟩")
    row_source += [
        "def rows : List Row := [" + ",".join(f"row{t:03}" for t in range(228)) + "]",
        "def at (t : Nat) : Row := rows.getD (t%228) ⟨[],0,[],[]⟩",
        f"end N228SpatialEightB.PrefixCertificates.Cut{s}Rows",
        "",
    ]
    row_path = base / f"Cut{s}Rows.lean"
    write_new_or_equal(row_path, "\n".join(row_source))
    ns = f"Cut{s}Depth{k}"
    lines = [
        f"import P196.N228SpatialEightB.PrefixCertificates.Cut{s}Rows",
        f"namespace N228SpatialEightB.PrefixCertificates.{ns}",
        "set_option Elab.async false",
        "set_option maxRecDepth 10000",
        f"/- Frozen graph SHA256 {sha(graph_path)}.",
        f"Frozen potential SHA256 {sha(pot_path)}.",
        "The numerical row checks and physical descriptor proof remain required. -/",
        f"def plateau : Nat := {pot['M']}",
    ]
    for t in range(228):
        entries = [(p * 19 + a, pot["potentialRows"][t][19 * i + a])
                   for i, p in enumerate(prev[t]) for a in range(19)]
        assert len(entries) == len(pot["potentialRows"][t])
        assert [x[0] for x in entries] == sorted(x[0] for x in entries)
        prior_words = [word(p, k - 1) for p in prev[t]]
        kept_words = [word(p, k) for p in graph["arc"]["domains"][t]]
        lines.append(f"def label{t:03} : Labels := ⟨{lit(prior_words)},{lit(kept_words)},{tree(entries)}⟩")
    lines += [
        "def labels : List Labels := [" + ",".join(f"label{t:03}" for t in range(228)) + "]",
        "def at (t : Nat) : Labels := labels.getD (t%228) ⟨[],[],.empty⟩",
        "def domain (t : Nat) : List (List Nat) := (at t).kept",
        f"end N228SpatialEightB.PrefixCertificates.{ns}",
        "",
    ]
    data_path = base / ns / "Data.lean"
    write_new_or_equal(data_path, "\n".join(lines))
    pilot_path = base / ns / "Phase000.lean"
    write_new_or_equal(pilot_path, "\n".join([
        f"import P196.N228SpatialEightB.PrefixCertificates.{ns}.Data",
        f"namespace N228SpatialEightB.PrefixCertificates.{ns}",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 8000000",
        f"theorem phase000_checked : rowCheckB Cut{s}Rows.row000 {k-1} plateau label000 label001=true := by decide",
        "#print axioms phase000_checked",
        f"end N228SpatialEightB.PrefixCertificates.{ns}",
        "",
    ]))
    meta = {
        "status": "UNVERIFIED LITERAL DATA AND PENDING KERNEL CERTIFICATES",
        "cut": s, "depth": k, "graph_sha256": sha(graph_path),
        "potential_sha256": sha(pot_path), "prior_sha256": sha(prev_path) if prev_path else None,
        "generator_sha256": sha(Path(__file__)), "rows_sha256": sha(row_path),
        "data_sha256": sha(data_path), "pilot_sha256": sha(pilot_path),
        "source_paths": [str(row_path), str(data_path), str(pilot_path)],
        "scope": "All source extensions and all 38 (z,b) choices are checked by Lean; no saved-edge completeness assumption.",
    }
    meta_path = ROOT / f"prefix_certificate_cut{s}_depth{k}_generation.json"
    meta_path.write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta))


if __name__ == "__main__":
    main()
