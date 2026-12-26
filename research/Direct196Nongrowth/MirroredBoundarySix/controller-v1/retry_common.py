"""Pure data utilities for the frozen three-module R1 controller."""
import ast
import difflib
import hashlib
import json
import types
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def dump(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def entry(raw):
    return dict(pin(raw), mode="100644", type="blob", content=raw.decode())


def shape(value):
    return {k: value[k] for k in ("bytes", "sha256", "git_blob")}


def tree(entries):
    root, records = {}, {}
    for path, item in entries.items():
        parts = path.split("/"); cursor = root
        require(parts and all(p not in ("", ".", "..") for p in parts), "Unsafe tree path")
        for part in parts[:-1]:
            cursor = cursor.setdefault(part, {})
        require(parts[-1] not in cursor, "Duplicate tree path")
        cursor[parts[-1]] = item["git_blob"]
    def walk(directory, prefix):
        rows = []
        for name, value in directory.items():
            child = isinstance(value, dict)
            digest = walk(value, prefix + name + "/") if child else value
            rows.append((name + ("/" if child else ""), "40000" if child else "100644", name, digest))
        raw = b"".join((mode + " " + name).encode() + b"\0" + bytes.fromhex(digest)
                       for _, mode, name, digest in sorted(rows))
        digest = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        records[prefix.rstrip("/")] = digest
        return digest
    return {"sha": walk(root, ""), "tree_count": len(records), "leaf_count": len(entries), "trees": records}


def load_module(name, raw):
    text = raw.decode(); ast.parse(text, filename=name)
    module = types.ModuleType("data_only_" + name.replace(".", "_"))
    module.__file__ = name
    exec(compile(text, name, "exec"), module.__dict__)
    return module


def spans(raw):
    text = raw.decode(); lines = text.splitlines(keepends=True)
    return {n.name: "".join(lines[n.lineno-1:n.end_lineno]).encode()
            for n in ast.parse(text).body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}


def inverse_recipe(before, after):
    a, b = before.decode(), after.decode()
    edits = []
    for tag, i, j, x, y in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag != "equal":
            edits.append({"original_offset": i, "before": a[i:j], "after": b[x:y]})
    current = a
    for item in reversed(edits):
        i = item["original_offset"]
        require(current[i:i+len(item["before"])] == item["before"], "Recipe forward span")
        current = current[:i] + item["after"] + current[i+len(item["before"]):]
    require(current == b, "Recipe forward whole")
    shift = 0
    for item in edits:
        item["current_offset"] = item["original_offset"] + shift
        shift += len(item["after"]) - len(item["before"])
    current = b
    for item in reversed(edits):
        i = item["current_offset"]
        require(current[i:i+len(item["after"])] == item["after"], "Recipe inverse span")
        current = current[:i] + item["before"] + current[i+len(item["after"]):]
    require(current == a, "Recipe inverse whole")
    return {"offset_units": "Unicode code points; UTF-8 whole identities are authoritative",
            "original": pin(before), "current": pin(after), "edits": edits}

