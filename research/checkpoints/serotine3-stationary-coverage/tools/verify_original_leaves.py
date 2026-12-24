"""Compare literal Lean rows to immutable saved JSON, without computing edges.

This is a serialization-provenance check, not Lean proof acceptance. The
parser accepts only the restricted none/some(Nat,[Nat,...]) data grammar.
It never executes Lean, the producer, graph search, or successor arithmetic.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

EXPECTED_JSON = "a46eafac2e1f072151d95fb669a9fe2408064af6f5cc06cd6b4d241f95750d7a"

def sha(data):
    return hashlib.sha256(data).hexdigest()

class LiteralParser:
    def __init__(self, text):
        self.tokens = []
        at = 0
        while at < len(text):
            if text[at:].strip() == "":
                break
            token = re.match(r"\s*(none|some|[0-9]+|[(),\[\]])", text[at:])
            if token is None:
                raise ValueError("Forbidden token at byte %d" % at)
            self.tokens.append(token.group(1))
            at += token.end()
        self.at = 0

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def eat(self, wanted):
        found = self.peek()
        if found != wanted:
            raise ValueError("Expected %r, found %r at token %d" % (wanted, found, self.at))
        self.at += 1

    def nat(self):
        value = self.peek()
        if value is None or re.fullmatch(r"[0-9]+", value) is None:
            raise ValueError("Expected Nat at token %d" % self.at)
        self.at += 1
        return int(value)

    def row(self):
        if self.peek() == "none":
            self.eat("none")
            return None
        self.eat("some")
        self.eat("(")
        rank = self.nat()
        self.eat(",")
        self.eat("[")
        targets = []
        if self.peek() != "]":
            targets.append(self.nat())
            while self.peek() == ",":
                self.eat(",")
                targets.append(self.nat())
        self.eat("]")
        self.eat(")")
        return (rank, targets)

    def rows(self):
        self.eat("[")
        output = []
        if self.peek() != "]":
            output.append(self.row())
            while self.peek() == ",":
                self.eat(",")
                output.append(self.row())
        self.eat("]")
        if self.peek() is not None:
            raise ValueError("Unconsumed data tokens")
        return output

def parse_source(data):
    text = data.decode("utf-8")
    start_marker = "def rows : List RowData := "
    assert text.count(start_marker) == 1
    prefix, tail = text.split(start_marker)
    body, suffix = tail.split("\ntheorem checked : ", 1)
    declaration = re.match(r"LinearBlockCheck ([0-9]+) ([0-9]+) rows := by\n", suffix)
    assert declaration is not None
    return int(declaration.group(1)), int(declaration.group(2)), LiteralParser(body).rows()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = args.root
    original_path = root / "data/stationary_triple_saved_graph.json"
    original_bytes = original_path.read_bytes()
    assert sha(original_bytes) == EXPECTED_JSON
    original = json.loads(original_bytes)
    graph = original["graph"]
    nodes, adjacency, components = graph["nodes"], graph["adjacency"], graph["component_ids"]
    assert len(nodes) == len(adjacency) == len(components)
    assert nodes == sorted(set(nodes))
    expected = {node:(component, targets) for node, component, targets in zip(nodes, components, adjacency)}
    folder = root / "P196/UniformSixRelaxationProbe"
    files = sorted(q for q in folder.iterdir() if re.fullmatch(r"StationaryGraphDataLinear[0-9]{6}\.lean", q.name))
    assert len(files) == 114
    visited = []
    records = []
    valid = invalid = edges = dead_ends = 0
    for block, path in enumerate(files):
        source = path.read_bytes()
        start, span, rows = parse_source(source)
        assert start == block * 722
        assert span == 722 and len(rows) == 722
        assert path.name == "StationaryGraphDataLinear%06d.lean" % start
        block_valid = block_edges = block_dead_ends = 0
        for offset, row in enumerate(rows):
            code = start + offset
            assert row == expected.get(code), (path.name, code, row, expected.get(code))
            visited.append(code)
            if row is None:
                invalid += 1
            else:
                valid += 1
                block_valid += 1
                edges += len(row[1])
                block_edges += len(row[1])
                if not row[1]:
                    dead_ends += 1
                    block_dead_ends += 1
        records.append({"path":str(path.relative_to(root)), "sha256":sha(source),
            "bytes":len(source), "start":start, "span":span,
            "valid_rows":block_valid, "adjacency_entries":block_edges,
            "valid_empty_adjacencies":block_dead_ends})
    assert visited == list(range(82308))
    assert valid == len(nodes) == 24909
    assert edges == sum(map(len, adjacency)) == 65540
    report = {"status":"SERIALIZATION_IDENTITY_PASS", "scope":"Exact saved-row identity; not mathematical graph certification",
        "method":"Restricted grammar parsing and exact ordered data comparison",
        "producer_executions":0, "graph_searches":0, "successor_recomputations":0,
        "json_path":str(original_path.relative_to(root)), "json_sha256":sha(original_bytes),
        "review_script_sha256":sha(Path(__file__).read_bytes()),
        "blocks":114, "rows_per_block":722, "identifier_interval":[0,82307],
        "identifier_count":len(visited), "valid_rows":valid, "invalid_rows":invalid,
        "adjacency_entries":edges, "valid_empty_adjacencies":dead_ends,
        "rank_metadata_identical":True, "adjacency_order_identical":True,
        "none_distinct_from_some_empty":True, "reviewed_sources":records}
    args.output.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k != "reviewed_sources"}, indent=2))

if __name__ == "__main__":
    main()
