"""Compare targeted split literal blocks to their full literals and saved JSON.
This checks data identity and order only; no graph arithmetic is executed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from verify_literals import LiteralParser, parse_source, EXPECTED_JSON

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--starts", nargs="+", type=int, required=True)
    args = parser.parse_args()
    root = args.root
    saved_bytes = (root / "data/stationary_triple_saved_graph.json").read_bytes()
    assert sha(saved_bytes) == EXPECTED_JSON
    saved = json.loads(saved_bytes)["graph"]
    expected = {node:(component, targets) for node, component, targets in
                zip(saved["nodes"], saved["component_ids"], saved["adjacency"])}
    prior_bytes = (root / "evidence/literal_provenance/REVIEWED114.json").read_bytes()
    prior = json.loads(prior_bytes)
    old_sources = {x["start"]:x for x in prior["reviewed_sources"]}
    folder = root / "P196/UniformSixRelaxationProbe"
    results = []
    for start in args.starts:
        assert start % 722 == 0 and 0 <= start < 82308
        original = folder / ("StationaryGraphDataLinear%06d.lean" % start)
        original_bytes = original.read_bytes()
        assert sha(original_bytes) == old_sources[start]["sha256"]
        old_start, old_span, old_rows = parse_source(original_bytes)
        assert (old_start, old_span, len(old_rows)) == (start, 722, 722)
        source = folder / ("StationaryGraphDataChunk%06d.lean" % start)
        source_bytes = source.read_bytes()
        text = source_bytes.decode()
        pattern = r"def part([0-9]{2}) : List RowData := (\[.*?\n\])\ntheorem part\1_checked : LinearBlockCheck ([0-9]+) ([0-9]+) part\1 := by\n"
        matches = list(re.finditer(pattern, text, re.S))
        assert len(matches) == 19 and text.count("def part") == 19
        rows = []
        part_records = []
        for index, match in enumerate(matches):
            assert int(match.group(1)) == index
            assert int(match.group(3)) == start+38*index
            assert int(match.group(4)) == 38
            literals = LiteralParser(match.group(2)).rows()
            assert len(literals) == 38
            rows.extend(literals)
            part_records.append({"part":index,"start":start+38*index,"span":38,
                "literal_body_sha256":sha(match.group(2).encode())})
        expected_concat = "def rows : List RowData := "+" ++ ".join("part%02d"%i for i in range(19))
        assert text.count(expected_concat+"\n") == 1
        assert text.count("def rows : List RowData := ") == 1
        assert "theorem checked : LinearBlockCheck %d 722 rows := by\n" % start in text
        assert len(rows) == 722 and rows == old_rows
        assert rows == [expected.get(i) for i in range(start,start+722)]
        results.append({"path":str(source.relative_to(root)),"sha256":sha(source_bytes),
            "bytes":len(source_bytes),"start":start,"span":722,
            "original_path":str(original.relative_to(root)),"original_sha256":sha(original_bytes),
            "literal_parts":part_records,"concatenation_order_identical":True,
            "original_full_rows_identical":True,"saved_json_rows_identical":True})
    report={"status":"SPLIT_SERIALIZATION_IDENTITY_PASS", "scope":"Data identity only; independent of Lean acceptance",
        "saved_json_sha256":sha(saved_bytes),"prior114_report_sha256":sha(prior_bytes),
        "review_script_sha256":sha(Path(__file__).read_bytes()),
        "parser_script_sha256":sha(Path(__file__).with_name("verify_literals.py").read_bytes()),
        "producer_executions":0,"graph_searches":0,"successor_recomputations":0,
        "verified_splits":results}
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"status":report["status"],"verified_splits":[{"start":r["start"],"sha256":r["sha256"],"parts":len(r["literal_parts"])} for r in results]}))

if __name__ == "__main__":
    main()
