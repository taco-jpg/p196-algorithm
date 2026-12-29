"""Parse controller source text without importing or executing any controller."""
import ast, hashlib, json
from pathlib import Path

BASE = Path(__file__).resolve().parent

def pin(data):
    return {"blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}

def inspect(name):
    data = (BASE / name).read_bytes()
    text = data.decode("utf-8")
    tree = ast.parse(text, filename=name)
    lines = text.splitlines(keepends=True)
    functions = []
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            body = "".join(lines[node.lineno-1:node.end_lineno])
            header = "".join(lines[node.lineno-1:node.body[0].lineno-1])
            functions.append({"name": node.name, "start_line": node.lineno,
                              "end_line": node.end_lineno, "header": header,
                              "complete_body_pin": pin(body.encode()),
                              "args": [a.arg for a in node.args.args]})
    return {"path": name, "pin": pin(data), "parse": "PASS", "functions": functions}

names = ["common.before.py", "restore.before.py", "gate.before.py", "bootstrap.py",
         "common.py", "restore.py", "gate.py"]
report = {"schema": "p196.construction.cp161.controller-ast-inspection.v1",
          "status": "PASS_AST_PARSE_ONLY", "files": [inspect(n) for n in names],
          "controller_imports_or_execution": 0, "native_invocations": 0,
          "raw_object_decodes": 0, "object_encodings": 0}
raw = (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode()
(BASE / "ast-inspection.json").write_bytes(raw)
print(json.dumps({"status": report["status"], "files": len(names),
                  "report_pin": pin(raw),
                  "current": {f["path"]: f["pin"] for f in report["files"][-3:]}}, sort_keys=True))
