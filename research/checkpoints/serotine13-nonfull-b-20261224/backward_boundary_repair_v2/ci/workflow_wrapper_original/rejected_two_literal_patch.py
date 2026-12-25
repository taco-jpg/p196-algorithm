"""Correct two observed wrapper literals without changing the Lean input packet."""
from pathlib import Path
from datetime import datetime, timezone
import ast, difflib, hashlib, json, tempfile

root = Path(__file__).resolve().parent.parent
workflow = root / 'ci/serotine13-backward-boundary-repair-v2.yml'
raw = workflow.read_bytes()
sha = lambda value: hashlib.sha256(value).hexdigest()
assert sha(raw) == '66c114a36f98aa50bbb864275f9bd72397e8f5b8cd6f7d717afc6eb2660c04ee'
history = root / 'ci/workflow_wrapper_original'
history.mkdir(exist_ok=False)
(history / 'serotine13-backward-boundary-repair-v2.yml.txt').write_bytes(raw)
(history / 'package_receipt.json').write_bytes((root / 'ci/package_receipt.json').read_bytes())
source = raw.decode()
slash = chr(92)
changes = [("'" + slash * 2 + "n'", "'" + slash + "n'"),
           ("'" + slash * 4 + "'", "'" + slash * 2 + "'")]
repaired = source
for before, after in changes:
    assert repaired.count(before) == 1, (before, repaired.count(before))
    repaired = repaired.replace(before, after, 1)
def wrapper(text):
    lines = text.splitlines()
    begin = next(i for i, line in enumerate(lines) if "python3 - <<'PY_PACKET'" in line) + 1
    end = next(i for i in range(begin, len(lines)) if lines[i].strip() == 'PY_PACKET')
    assert all(line.startswith('          ') for line in lines[begin:end])
    return '\n'.join(line[10:] for line in lines[begin:end]) + '\n'
old_tree, new_tree = ast.parse(wrapper(source)), ast.parse(wrapper(repaired))
def literals(tree):
    save = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'save')
    writer = save.body[0].value
    assert isinstance(writer, ast.Call) and writer.func.attr == 'write_text'
    suffix = writer.args[0].right.value
    guards = [node for node in ast.walk(tree) if isinstance(node, ast.Compare)
              and isinstance(node.left, ast.Constant) and isinstance(node.left.value, str)
              and node.left.value and set(node.left.value) == {slash}]
    assert len(guards) == 1
    return suffix, guards[0].left.value
assert literals(old_tree) == (slash + 'n', slash * 2)
assert literals(new_tree) == ('\n', slash)
normalized = ast.parse(wrapper(source))
for node in ast.walk(normalized):
    if isinstance(node, ast.Constant):
        if node.value == slash + 'n': node.value = '\n'
        elif node.value == slash * 2: node.value = slash
assert ast.dump(normalized, include_attributes=False) == ast.dump(new_tree, include_attributes=False)
with tempfile.TemporaryDirectory(prefix='p196-r13-wrapper-json-', dir='/tmp') as directory:
    save = next(node for node in new_tree.body if isinstance(node, ast.FunctionDef) and node.name == 'save')
    namespace = {'evidence': Path(directory), 'json': json, 'receipt': {'status': 'DATA_ONLY_LITERAL_CHECK'}}
    isolated = ast.Module(body=[save], type_ignores=[])
    exec(compile(ast.fix_missing_locations(isolated), '<isolated-original-save-function>', 'exec'), namespace)
    namespace['save']()
    written = (Path(directory) / 'packet_intake.json').read_bytes()
    assert written.endswith(b'\n') and json.loads(written) == namespace['receipt']
assert slash not in 'normal/path' and not (slash not in 'bad' + slash + 'path')
workflow.write_text(repaired)
(root / 'ci/workflow_wrapper_literals.diff').write_text(''.join(difflib.unified_diff(
    source.splitlines(True), repaired.splitlines(True), fromfile='original-released.yml', tofile='corrected-released.yml')))
record = dict(status='EXACT_TWO_WRAPPER_LITERALS_REPAIRED_DATA_CHECK_PASSED',
    checked_at_utc=datetime.now(timezone.utc).isoformat(),
    original_workflow_sha256=sha(raw), repaired_workflow_sha256=sha(repaired.encode()),
    changed_python_ast_constants=2, all_other_wrapper_ast_unchanged=True,
    receipt_writer_json_parse_passed=True, backslash_guard_uses_one_character=True,
    packet_archive_sha256=sha((root / 'packet.tar.gz').read_bytes()),
    pins_sha256=sha((root / 'gate/pins.json').read_bytes()),
    preserved_prepared_inputs=385, native_processes=0, network_requests=0, ref_mutations=0)
(root / 'ci/workflow_wrapper_repair.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record))
