"""Shared static-review helpers; no model, query, source generator or Lean execution."""
import ast
import collections
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUTHOR = Path("/workspace/scratch/494839441414/frontier_terminal65_negative_certificate")
ORIGINAL = Path("/workspace/scratch/494839441414/root_third_terminal65_execution")
PRIOR = Path("/workspace/scratch/494839441414/frontier_terminal65_source_review")
NS = "W20ScalarT240.Terminal53PersistentThreeColumnLateCut"
STEM = "P196." + NS

def pin(value):
    raw = value.encode("utf-8") if isinstance(value, str) else value
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n"

def three_fields(value):
    return {k: value[k] for k in ("git_blob", "bytes", "sha256")}

class Review:
    def __init__(self, name):
        self.name = name
        self.checks = []
        self.inputs = []

    def summarized(self, value):
        s = encode(value)
        if len(s) <= 500:
            return value
        return {"complete_json_pin": pin(s), "items": len(value) if hasattr(value, "__len__") else None}

    def eq(self, name, actual, expected=True):
        ok = actual == expected
        self.checks.append({"name": name, "pass": ok,
                            "actual": self.summarized(actual), "expected": self.summarized(expected)})
        if not ok:
            raise AssertionError(self.name + ": " + name)

    def read(self, path, expected=None):
        path = Path(path)
        raw = path.read_bytes()
        p = pin(raw)
        if expected is not None:
            self.eq("complete input identity " + path.name, p, three_fields(expected))
        self.inputs.append({"path": str(path), **p})
        return raw.decode("utf-8")

    def json(self, path, expected=None):
        return json.loads(self.read(path, expected))

    def finish(self, name, details):
        result = {"schema": "p196-terminal65-independent-" + self.name + "-comparison-v1",
                  "status": "PASS_STATIC_SOURCE_SAVED_DATA_ONLY", "check_count": len(self.checks),
                  "inputs": self.inputs, "checks": self.checks, **details,
                  "invocations": {"Lean": 0, "model": 0, "query": 0, "generator": 0, "extractor": 0}}
        t = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        (HERE / name).write_text(t)
        return {"file": name, "checks": len(self.checks), **pin(t)}

def exact_index(review):
    return review.json(AUTHOR / "SOURCE_INDEX.json", {
        "git_blob": "b297dc0fe7f796a124c0614f6a3ce4c0d2b9bb9e", "bytes": 74123,
        "sha256": "f19d97d892874ef46c9445ec0b1c3660d428ae328950a14a928456f6862770f3"})

def exact_manifest(review):
    return review.json(AUTHOR / "MANIFEST.json", {
        "git_blob": "e46781e345a98b455333ef2149d3b220486d1bf8", "bytes": 6042,
        "sha256": "9eb91dc15e7d0345312ffa2e2bda7cd8d08cf80812b478eb150e1241b08f2797"})

def literal_rows(text):
    if re.fullmatch(r"[\[\],0-9\s]*", text) is None:
        raise ValueError("Not an exact Nat list literal")
    value = ast.literal_eval(text)
    if not isinstance(value, list) or any(not isinstance(q, list) or
            any(type(x) is not int or x < 0 for x in q) for q in value):
        raise ValueError("Not a Nat row list")
    return value

def parse_declarations(text):
    starts = list(re.finditer(r"(?m)^(def|theorem)\s+([A-Za-z0-9_]+)\b", text))
    output = []
    for j, m in enumerate(starts):
        end = starts[j + 1].start() if j + 1 < len(starts) else len(text)
        piece = text[m.start():end]
        delimiter = re.search(r"(?m)^(?:#print\b|end\b|/--)", piece)
        if delimiter:
            piece = piece[:delimiter.start()]
        full = piece.rstrip()
        separator = re.search(r"\s*:=\s*", full)
        if separator is None:
            raise ValueError("Finite source declaration missing definition")
        typ = full[:separator.start()].rstrip()
        body_start = separator.end()
        body = full[body_start:].lstrip()
        body_start = len(full) - len(body)
        sep = full[len(typ):body_start]
        output.append({"name": m.group(2), "kind": m.group(1), "full": full,
                       "type": typ, "separator": sep, "body": body, "offset": m.start(),
                       "full_pin": pin(full), "type_pin": pin(typ), "body_pin": pin(body)})
    return output

def parse_tree(text):
    token_re = re.compile(r"\s*(\.empty|\.node|\(|\)|\[|\]|,|[0-9]+)")
    tokens = []
    cursor = 0
    while cursor < len(text):
        m = token_re.match(text, cursor)
        if m is None:
            if not text[cursor:].strip():
                break
            raise ValueError("Unexpected PrefixTree syntax")
        tokens.append(m.group(1))
        cursor = m.end()
    position = 0
    def consume(expected=None):
        nonlocal position
        if position >= len(tokens):
            raise ValueError("Truncated PrefixTree")
        value = tokens[position]
        position += 1
        if expected is not None and value != expected:
            raise ValueError("Unexpected PrefixTree token")
        return value
    def tree():
        if tokens[position] == ".empty":
            consume(".empty")
            return [], 0
        consume("(")
        consume(".node")
        left, lh = tree()
        consume("[")
        row = []
        while tokens[position] != "]":
            row.append(int(consume()))
            if tokens[position] == ",":
                consume(",")
            elif tokens[position] != "]":
                raise ValueError("Malformed row literal")
        consume("]")
        right, rh = tree()
        consume(")")
        return left + [row] + right, 1 + max(lh, rh)
    rows, height = tree()
    if position != len(tokens):
        raise ValueError("Unconsumed PrefixTree tokens")
    return rows, height
