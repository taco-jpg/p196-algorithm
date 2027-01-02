#!/usr/bin/env python3
"""Parse and compile exact source text without importing or executing the subject."""
import ast
import hashlib
import json
import pathlib
import platform
import sys
import textwrap

def text_pin(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def verify(input_path, document_root):
    spec = json.loads(pathlib.Path(input_path).read_text(encoding="utf-8"))
    assert spec["schema"] == "P196_NATIVE36_CPYTHON_SYNTAX_ONLY_INPUTS_V1"
    root = pathlib.Path(document_root)
    checks = []
    findings = []
    documents = {}
    parsed = {}
    def check(label, value, detail=None):
        row = {"check": label, "passed": bool(value)}
        if detail is not None:
            row["detail"] = detail
        checks.append(row)
        if not value:
            findings.append(row)
    for key, pin in spec["documents"].items():
        raw = (root / pin["git_blob"]).read_bytes()
        check("whole immutable bytes: " + key, text_pin(raw) == pin)
        documents[key] = raw.decode("utf-8")
    if findings:
        raise AssertionError("Input identity mismatch")
    def syntax(key, source, expect_error=False, expected_line=None):
        try:
            tree = ast.parse(source, filename=key + ".py", mode="exec")
            compile(tree, key + ".py", "exec", dont_inherit=True)
        except SyntaxError as error:
            detail = {"type": type(error).__name__, "message": error.msg,
                      "line": error.lineno, "offset": error.offset, "text": error.text}
            check("CPython rejects original measured source: " + key,
                  expect_error and (expected_line is None or error.lineno == expected_line), detail)
            return None
        check("CPython ast.parse and compile without execution: " + key, not expect_error)
        parsed[key] = tree
        return tree
    syntax("failed_native35_controller", documents["failed_controller"], True, 3849)
    syntax("three_site_repaired_controller", documents["repaired_controller"])
    final_tree = syntax("final_native36_controller", documents["final_controller"])
    syntax("corrected_authority_block", "def generated_authority_only():\n" + documents["corrected_authority_block"])
    syntax("native35_zero_entry_block", "def generated_history_only():\n" + documents["zero_entry_block"])
    old = documents["failed_controller"]
    old_block = documents["failed_authority_block"]
    expected = old
    expected_block = old_block
    for item in spec["primitive_string_edits"]:
        before, after = item["before"], item["after"]
        check("one original primitive field: " + item["field"], expected.count(before) == 1)
        check("one original block primitive field: " + item["field"], expected_block.count(before) == 1)
        expected = expected.replace(before, after, 1)
        expected_block = expected_block.replace(before, after, 1)
        expression = ast.parse(item["new_expression"], mode="eval").body
        valid_call = (isinstance(expression, ast.Call) and isinstance(expression.func, ast.Attribute)
                      and isinstance(expression.func.value, ast.Name)
                      and expression.func.value.id == "json" and expression.func.attr == "loads"
                      and len(expression.args) == 1 and isinstance(expression.args[0], ast.Constant)
                      and isinstance(expression.args[0].value, str) and not expression.keywords)
        check("exact JSON-only primitive expression: " + item["field"], valid_call)
        if valid_call:
            check("primitive value preserved: " + item["field"],
                  json.loads(expression.args[0].value) == item["expected_value"])
    check("only the three primitive expressions changed in repair subject",
          expected == documents["repaired_controller"])
    check("only the three primitive expressions changed in generated authority block",
          expected_block == documents["corrected_authority_block"])
    check("whole corrected authority block appears once in final controller",
          documents["final_controller"].count(documents["corrected_authority_block"]) == 1)
    check("whole exact zero-entry block appears once in final controller",
          documents["final_controller"].count(documents["zero_entry_block"]) == 1)
    check("no malformed primitive-string raw delimiter remains",
          'json.loads(r""""' not in documents["final_controller"])
    if final_tree is not None:
        literal_json_calls = 0
        for node in ast.walk(final_tree):
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name) and node.func.value.id == "json"
                and node.func.attr == "loads" and len(node.args) == 1
                and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str)):
                json.loads(node.args[0].value)
                literal_json_calls += 1
        check("all embedded literal json.loads arguments decode", literal_json_calls > 0,
              {"literal_json_calls": literal_json_calls})
        for item in spec["primitive_string_edits"]:
            matches = []
            for node in ast.walk(final_tree):
                if (isinstance(node, ast.Compare) and isinstance(node.left, ast.Subscript)
                    and isinstance(node.left.value, ast.Name) and node.left.value.id == "ratification34"
                    and isinstance(node.left.slice, ast.Constant) and node.left.slice.value == item["field"]
                    and len(node.comparators) == 1):
                    call = node.comparators[0]
                    if (isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute)
                        and isinstance(call.func.value, ast.Name) and call.func.value.id == "json"
                        and call.func.attr == "loads" and len(call.args) == 1
                        and isinstance(call.args[0], ast.Constant) and isinstance(call.args[0].value, str)):
                        matches.append(json.loads(call.args[0].value))
            check("final AST preserves exact ratification primitive: " + item["field"],
                  matches == [item["expected_value"]])
    runtime_lines = lambda s: [line for line in s.splitlines() if 'OUT.parent/("native' in line]
    check("two literal native311 runtime protocol lines unchanged",
          runtime_lines(old) == runtime_lines(documents["final_controller"])
          and len(runtime_lines(old)) == 2
          and all("native311-runtime-" in line for line in runtime_lines(old)))
    workflow = documents["workflow"]
    start_marker = "          python3 - <<'PY'\n"
    end_marker = "\n          PY\n"
    check("one exact bootstrap Python heredoc", workflow.count(start_marker) == 1)
    bootstrap = textwrap.dedent(workflow.split(start_marker, 1)[1].split(end_marker, 1)[0]) + "\n"
    bootstrap_tree = syntax("workflow_bootstrap", bootstrap)
    check("workflow parses and compiles after whole pin verification before controller write",
          bootstrap.index("assert actual==pin") < bootstrap.index("parsed=ast.parse(")
          < bootstrap.index("compile(parsed,") < bootstrap.index(".write_bytes(raw)"))
    check("subject is never executed by this syntax-only checker", True)
    return {
        "schema": "P196_NATIVE36_CPYTHON_SYNTAX_ONLY_RESULT_V1",
        "status": "COMPLETE_SYNTAX_ONLY_PASS" if not findings else "SYNTAX_ONLY_FINDINGS",
        "python": {"implementation": platform.python_implementation(), "version": sys.version},
        "input": text_pin(pathlib.Path(input_path).read_bytes()),
        "subjects": spec["documents"],
        "comparisons": len(checks), "findings": findings, "checks": checks,
        "execution": {"subject_module_executions": 0, "Lean_invocations": 0,
                      "source_or_type_compiler_invocations": 0, "network_requests_by_checker": 0},
    }

if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        raise SystemExit("usage: SyntaxOnly.py INPUT.json DOCUMENT_DIRECTORY [OUTPUT.json]")
    result = verify(sys.argv[1], sys.argv[2])
    encoded = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if len(sys.argv) == 4:
        pathlib.Path(sys.argv[3]).write_text(encoded, encoding="utf-8")
    print(encoded, end="")
    raise SystemExit(0 if not result["findings"] else 1)
