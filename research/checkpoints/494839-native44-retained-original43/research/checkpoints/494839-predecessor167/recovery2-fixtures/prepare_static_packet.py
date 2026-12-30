"""AST/source comparison only; never import or execute either subject."""
import ast
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
checks = []

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def save(name, value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
    (HERE / name).open("xb").write(raw)
    return pin(raw)

def check(name, result):
    checks.append({"name": name, "pass": bool(result)})
    if not result:
        raise AssertionError(name)

fixture = (HERE / "tests.py").read_text()
reader = (HERE / "reference/reader.py").read_text()
ft, rt = ast.parse(fixture, "tests.py"), ast.parse(reader, "reader.py")
compile(ft, "tests.py", "exec")
compile(rt, "reader.py", "exec")
check("both whole sources parse/compile without execution", True)
fd = {n.name: n for n in ft.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
rd = {n.name: n for n in rt.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
assign = {t.id: n.value for n in ft.body if isinstance(n, ast.Assign)
          for t in n.targets if isinstance(t, ast.Name)}
tests = {k: v for k, v in fd.items() if k.startswith("test_")}
order = [n.id for n in assign["TESTS"].elts]
check("exact ordered twelve distinct tests", len(tests) == 12 and order == sorted(tests) and len(set(order)) == 12)
check("required count literal12", ast.literal_eval(assign["REQUIRED_TESTS"]) == 12)
check("reader exact source identity", ast.literal_eval(assign["READER_PIN"]) == pin(reader))
check("reader frozen Git identity", pin(reader)["git_blob"] == "d45eb7cd186b5b8ae2db7d4017031f25baf65093")
cfg = json.loads((HERE / "reference/INPUTS.inert.json").read_bytes())
hp = ast.literal_eval(assign["HISTORY_PINS"])
check("three exact history pins", hp == cfg["bindings"] and len(hp) == 3)
names = {"terminal_metadata": "ORIGINAL_TERMINAL.json", "first_request_failure": "FIRST_REQUEST_FAILURE.json",
         "first_request_latch": "FIRST_REQUEST_LATCH.json"}
for label, name in names.items():
    raw = (BASE / "runtime_native195_recovery2/gate" / name).read_bytes()
    check("whole frozen history " + label, pin(raw) == hp[label])
    (HERE / "reference" / name).open("xb").write(raw)

def record(text, node):
    first = min([node.lineno] + [d.lineno for d in getattr(node, "decorator_list", [])])
    full = "".join(text.splitlines(keepends=True)[first-1:node.end_lineno])
    return {"name": node.name, "first_line": first, "last_line": node.end_lineno,
            "full": full, "pin": pin(full)}

reader_records = [record(reader, n) for n in rd.values()]
fixture_records = [record(fixture, n) for n in fd.values()]
api_class = {n.name: n for n in rd["API"].body if isinstance(n, ast.FunctionDef)}
calls = []
for n in ast.walk(ft):
    if not isinstance(n, ast.Call) or not isinstance(n.func, ast.Attribute) or not isinstance(n.func.value, ast.Name):
        continue
    owner, name = n.func.value.id, n.func.attr
    target = rd.get(name) if owner in {"api", "reader"} else api_class.get(name) if owner == "client" else None
    if target is None or not isinstance(target, ast.FunctionDef):
        continue
    params = [a.arg for a in target.args.posonlyargs + target.args.args]
    if owner == "client":
        params = params[1:]
    keyword_names = {a.arg for a in target.args.kwonlyargs} | set(params)
    keywords = [k.arg for k in n.keywords]
    check("called positional API " + str(n.lineno) + ":" + name, len(n.args) <= len(params))
    check("called keyword API " + str(n.lineno) + ":" + name, all(k in keyword_names for k in keywords))
    calls.append({"line": n.lineno, "owner": owner, "name": name, "positional": len(n.args), "keywords": keywords,
                  "source": ast.get_source_segment(fixture, n), "full_target": record(reader, target)})

coverage = [
    "Duplicate/nested JSON, invalid UTF8, raw binary byte/SHA/Git pins and each mismatched field.",
    "Fixed config/limits/attempt/count, three exact histories and repinned semantic mutation negatives.",
    "Cancelled original run/job identities, complete job page, missing or duplicate job rejection.",
    "Trusted HTTPS redirects, userinfo/port/fragment/host spoof rejection and automatic redirect disabled.",
    "Exact stream cap, zero-byte stream, binary/CRLF preservation, bounded reads and complete pins.",
    "One-byte overflow preserves exactly the permitted prefix; nonbyte response is not encoded.",
    "Pre-read, post-read, post-EOF and final deadlines; equality at the deadline remains accepted.",
    "Interrupted prefix and mocked complete main failure path, partial pins, prior UNKNOWN and no retries.",
    "Final file-hash deadline, size bound, regular nonsymlink file and unchanged bytes after rejection.",
    "Exclusive stream/output/acquisition latch; existing latch prevents any log call or download.",
    "Actual activation validator with seven mocked Git reads, both full inverses, source tree and changed-path checks.",
    "Actual mocked API metadata/302/storage sequence, token stripping, raw download, audit and bounded negatives.",
]
for i, name in enumerate(order):
    text = ast.get_source_segment(fixture, tests[name])
    check("behavioral assertions " + name, "require(" in text)
    if i != 4:
        check("rejection coverage " + name, "rejects(" in text)
    check("no process or socket call " + name,
          not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                  and isinstance(n.func.value, ast.Name) and n.func.value.id in {"subprocess", "socket"}
                  for n in ast.walk(tests[name])))
check("mandatory --report CLI", 'parser.add_argument("--report", required=True' in fixture)
check("all cases under external IO denial", "with deny_external_io():" in fixture)
check("standalone reader and fixture main guarded", 'if __name__ == "__main__":' in reader and 'if __name__ == "__main__":' in fixture)
for owner, name in [("socket", "create_connection"), ("socket.socket", "connect"), ("subprocess", "run"), ("subprocess", "Popen")]:
    check("explicit IO denial " + owner + "." + name, '(' + owner + ', "' + name + '")' in fixture)
api_pin = save("COMPLETE_API.json", {
    "schema": "P196.native195-recovery2-fixture-complete-api.v1", "status": "SOURCE_ONLY_NOT_INVOKED",
    "reader": pin(reader), "fixture": pin(fixture), "reader_declarations": reader_records,
    "fixture_declarations": fixture_records, "actual_calls": calls,
    "coverage": [{"case": i+1, "name": n, "scope": coverage[i]} for i, n in enumerate(order)],
    "tests_required": 12, "fixture_invocations": 0, "reader_function_invocations": 0,
    "network_calls": 0, "subprocess_calls": 0,
})
comparison = save("AUTHOR_COMPARISON.json", {
    "schema": "P196.native195-recovery2-fixture-static-comparison.v1", "status": "PASS_STATIC_SOURCE_API_ONLY",
    "fixture": pin(fixture), "reader": pin(reader), "api": api_pin, "checks": checks, "check_count": len(checks),
    "test_names": order, "actual_api_calls_checked": len(calls),
    "fixture_executed": False, "reader_imported_or_invoked": False, "original_log_or_payload_access": False,
    "qualification": "Only AST parsing and compile-to-code checks were executed. No generated case or imported reader body ran.",
})
print(json.dumps({"fixture": pin(fixture), "api": api_pin, "comparison": comparison,
                  "checks": len(checks), "cases": len(tests), "fixture_invocations": 0}))
