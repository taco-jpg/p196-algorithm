"""Identify only byte-identical canonical finite-checker inputs.

No transition, pruning, period, or graph search is rerun. Distinct original
phases retain individual map entries even when their checker inputs agree.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys
import tarfile
import sqlite3
import zlib

ROOT = Path(__file__).resolve().parent
PRODUCER = ROOT.parent / "periodic_bulk"
sys.path.insert(0, str(PRODUCER))
import periodic_native as P


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decode(value, width):
    ans = [0] * width
    for i in range(width - 1, -1, -1):
        ans[i] = value % 19
        value //= 19
    assert value == 0
    return ans


def domains(path, expected=None):
    raw = path.read_bytes()
    if expected is not None:
        assert digest(raw) == expected
    text = raw.decode()
    key = text.index('"arc"')
    start = text.index(":", key) + 1
    while text[start].isspace():
        start += 1
    arc, _ = json.JSONDecoder().raw_decode(text, start)
    return arc["domains"]


def archived_potential(entry):
    path = PRODUCER / entry["archive"]
    assert digest(path.read_bytes()) == entry["archive_sha256"]
    with tarfile.open(path, "r:gz") as tf:
        raw = tf.extractfile(entry["potential_member"]).read()
    assert digest(raw) == entry["potential_sha256"]
    return json.loads(raw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--catalog", default="SPATIAL8_CERTIFICATE_CATALOG_PARTIAL1.json")
    ap.add_argument("--out", default="prefix_checker_exact_input_classes.json")
    args = ap.parse_args()
    catalog_path = PRODUCER / args.catalog
    catalog_raw = catalog_path.read_bytes()
    catalog = json.loads(catalog_raw)
    bulk = {}
    db = sqlite3.connect(ROOT / (args.out + ".sqlite"))
    db.execute("CREATE TABLE IF NOT EXISTS inputs (sha TEXT PRIMARY KEY, idx INTEGER, payload BLOB)")
    db.execute("CREATE TABLE IF NOT EXISTS metadata (key TEXT PRIMARY KEY, payload TEXT)")
    saved = db.execute("SELECT payload FROM metadata WHERE key='checkpoint'").fetchone()
    if saved:
        resume = json.loads(saved[0])
        assert resume["catalog_sha256"] == digest(catalog_raw)
        groups, levels, phase_map = resume["classes"], resume["levels"], resume["phase_map"]
    else:
        groups, levels, phase_map = [], [], []
    completed = {(x["cut"],x["depth"]) for x in levels}
    for entry in catalog["certificates"]:
        s, k = entry["cut"], entry["depth"]
        if (s,k) in completed: continue
        if s not in bulk:
            bulk[s] = P.Bulk([15, 5, 3, 17, 14, 12, 16, 14], s)
        B = bulk[s]
        pot = archived_potential(entry)
        assert pot["cut"] == s and pot["k"] == k and pot["T"] == 228
        kept = domains(PRODUCER / entry["graph"], entry["graph_sha256"])
        prior = ([[0] for _ in range(228)] if k == 1 else
                 domains(PRODUCER / pot["prior"], pot["prior_sha256"]))
        labels = []
        for t in range(228):
            vals = pot["potentialRows"][t]
            assert len(vals) == 19 * len(prior[t])
            pairs = [[19*p+a, vals[19*i+a]]
                     for i,p in enumerate(prior[t]) for a in range(19)]
            labels.append([[decode(p,k-1) for p in prior[t]],
                           [decode(p,k) for p in kept[t]], pairs])
        local = []
        for t in range(228):
            f = B.frame("right",t)
            row = [B.word(t),f["lowIn"],f["highLeft0"],f["targetLeft"]+B.word(t+1)]
            data = [row,k-1,pot["M"],labels[t],labels[(t+1)%228]]
            exact = json.dumps(data,separators=(",",":")).encode()
            h = digest(exact)
            loc = {"cut":s,"depth":k,"phase":t}
            found = db.execute("SELECT idx,payload FROM inputs WHERE sha=?",(h,)).fetchone()
            if found:
                index, payload = found
                assert zlib.decompress(payload) == exact, "SHA collision is not accepted as equality"
                groups[index]["phases"].append(loc)
            else:
                index = len(groups)
                db.execute("INSERT INTO inputs VALUES (?,?,?)",(h,index,zlib.compress(exact,1)))
                groups.append({"id":index,"input_sha256":h,"representative":loc,
                               "phases":[loc],"candidate_states":len(prior[t])*19,
                               "hidden_checks":len(prior[t])*19*38,
                               "canonical_input_bytes":len(exact)})
            local.append(index)
            phase_map.append({**loc,"class":index})
        levels.append({"cut":s,"depth":k,"original_phases":228,
                       "exact_classes":len(set(local)),
                       "candidate_states":sum(len(x)*19 for x in prior),
                       "maximum_phase_candidates":max(len(x)*19 for x in prior),
                       "maximum_phase_prior":max(map(len,prior)),
                       "phase_classes":local})
        print(json.dumps({key:value for key,value in levels[-1].items()
                          if key!="phase_classes"}),flush=True)
        checkpoint={"catalog_sha256":digest(catalog_raw),"classes":groups,"levels":levels,"phase_map":phase_map}
        db.execute("INSERT OR REPLACE INTO metadata VALUES ('checkpoint',?)",(json.dumps(checkpoint),))
        db.commit()
        interim={**checkpoint,"status":"PARTIAL EXACT INPUT INDEX; NUMERIC LEAN GATES PENDING","source_sha256":digest(Path(__file__).read_bytes()),"completed_levels":len(levels)}
        temp=ROOT/(args.out+".tmp")
        temp.write_text(json.dumps(interim,indent=2)+"\n")
        temp.replace(ROOT/args.out)
    result={"status":"EXACT INPUT REUSE INDEX ONLY; NUMERIC LEAN CHECKS PENDING",
            "catalog":str(catalog_path),"catalog_sha256":digest(catalog_raw),
            "source_sha256":digest(Path(__file__).read_bytes()),
            "definition":"Complete (Row,k,M,source Labels,target Labels) inputs; potential trees are determined by their ordered key/value pairs using the fixed balanced-tree generator.",
            "original_phase_count":len(phase_map),"exact_input_class_count":len(groups),
            "all_original_phases_retained":True,"graph_recomputed":False,
            "levels":levels,"classes":groups,"phase_map":phase_map}
    out=ROOT/args.out
    out.write_text(json.dumps(result,indent=2)+"\n")
    db.commit()
    db.close()
    print(json.dumps({"out":str(out),"sha256":digest(out.read_bytes()),
                      "original_phases":len(phase_map),"classes":len(groups)}),flush=True)


if __name__ == "__main__":
    main()
