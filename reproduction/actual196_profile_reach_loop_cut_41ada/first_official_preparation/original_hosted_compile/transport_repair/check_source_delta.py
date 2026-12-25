from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f/loop_cut_transport_repair1_source_0002')
old = (ROOT / 'history/original_restore_inputs.py').read_text()
new = (ROOT / 'restore_inputs.py').read_text()
derivation = json.loads((ROOT / 'source_derivation.json').read_bytes())
contract = json.loads((ROOT / 'repair_contract.json').read_bytes())
sha = lambda value: hashlib.sha256(value.encode()).hexdigest()
checks = []
def require(value, name):
    if not value:
        raise ValueError(name)
    checks.append({'name': name, 'pass': True})

require(sha(old) == derivation['parent_sha256'], 'Exact original restorer bytes')
require(sha(new) == derivation['output_sha256'], 'Exact repaired restorer bytes')
current = old
for index, edit in enumerate(derivation['edits']):
    require(sha(current) == edit['before_sha256'], f'Forward input {index}')
    offsets = []
    start = 0
    while True:
        found = current.find(edit['before'], start)
        if found < 0:
            break
        offsets.append(found)
        start = found + len(edit['before'])
    require(offsets == edit['offsets'] and len(offsets) == (2 if index == 6 else 1), f'Exact substitution {index}')
    for offset in reversed(offsets):
        current = current[:offset] + edit['after'] + current[offset + len(edit['before']):]
    require(sha(current) == edit['after_sha256'], f'Forward output {index}')
require(current == new and len(derivation['edits']) == 7, 'Exactly seven forward edit operations')
for index, edit in reversed(list(enumerate(derivation['edits']))):
    for offset in reversed(edit['after_offsets']):
        require(current[offset:offset + len(edit['after'])] == edit['after'], f'Exact inverse {index}')
        current = current[:offset] + edit['before'] + current[offset + len(edit['after']):]
require(current == old, 'Complete inverse restores original')
old_ast, new_ast = ast.parse(old), ast.parse(new)
def functions(tree, source):
    result = {}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            result[node.name] = ast.get_source_segment(source, node)
        elif isinstance(node, ast.ClassDef):
            for method in node.body:
                if isinstance(method, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    result[node.name + '.' + method.name] = ast.get_source_segment(source, method)
    return result
before, after = functions(old_ast, old), functions(new_ast, new)
changed = {'Restorer.__init__', 'Restorer.blob', 'Restorer.restore_inputs', 'main'}
unchanged = []
for name, body in before.items():
    if name not in changed:
        require(after.get(name) == body, 'Unchanged complete function ' + name)
        unchanged.append(name)
require(set(after) - set(before) == {'Restorer.blob_response'}, 'Only new transport helper added')
require(set(before) <= set(after), 'No original function removed')
old_request = before['Restorer.blob'].split('request = urllib.request.Request(', 1)[1].split('bound = ', 1)[0]
new_request = after['Restorer.blob'].split('request = urllib.request.Request(', 1)[1].split('bound = ', 1)[0]
require(old_request == new_request, 'Exact original URL/token/headers Request construction')
old_guards = before['Restorer.blob'].split("need(len(raw) <= bound", 1)[1]
new_guards = after['Restorer.blob'].split("need(len(raw) <= bound", 1)[1]
require(old_guards == new_guards, 'All original bounded response/JSON/base64/hash/cache guards unchanged')
helper = next(m for n in new_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Restorer'
              for m in n.body if isinstance(m, ast.FunctionDef) and m.name == 'blob_response')
loop = next(n for n in helper.body if isinstance(n, ast.For))
require(ast.unparse(loop.iter) == 'range(1, 4)', 'At most three exact GET attempts')
attempt = next(n for n in loop.body if isinstance(n, ast.Try))
require(ast.unparse(attempt.handlers[0].type) == 'urllib.error.HTTPError', 'Every HTTPError caught first')
require(isinstance(attempt.handlers[0].body[-1], ast.Raise), 'HTTPError immediately re-raised without retry')
require(not any(isinstance(n, ast.Call) and ast.unparse(n.func) == 'time.sleep'
                for n in ast.walk(attempt.handlers[0])), 'No HTTP backoff or retry')
require('http.client.RemoteDisconnected, ConnectionError, TimeoutError' in after['Restorer.blob_response'],
        'Narrow connection exception allowlist')
require('error.reason if isinstance(error, urllib.error.URLError) else error' in after['Restorer.blob_response'],
        'URLError retries only its exact eligible nested connection cause')
require('retry = connection_failure and attempt < 3' in after['Restorer.blob_response'],
        'Exact bounded connection-only retry predicate')
require('self.opener.open(request, timeout=60)' in after['Restorer.blob_response'],
        'Same Request object and original60-second timeout')
require('raw = response.read(bound + 1)' in after['Restorer.blob_response'],
        'Same bounded response read')
require('time.sleep(attempt)' in after['Restorer.blob_response'], 'Only1/2-second retry delays')
require('last_git_blob_transport' in after['main'], 'Existing selected failure JSON carries exact attempt context')
require('git_blob_transport_log_sha256' in after['Restorer.restore_inputs'],
        'Successful restoration retains complete trace identity')
for forbidden in ('self.token', 'request.full_url', 'request.headers', 'str(error)', 'str(cause)', 'repr(error)'):
    require(forbidden not in after['Restorer.blob_response'], 'Nonsecret diagnostic restriction ' + forbidden)
require(contract['unchanged']['required_paths'] == 1040 and contract['unchanged']['content_payloads'] == 695,
        'Original1040/695 restoration scope')
require(contract['unchanged']['outer_restoration_seconds'] == 1800,
        'Original outer restoration deadline retained')
require(contract['unchanged']['mathematical_source_sha256'] ==
        '1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f',
        'Original mathematical source remains exact')
require(contract['unchanged']['harness_sha256'] ==
        'e01381ee9a6aa2e61b3aef99285299c72916f7effb1c8f31eb4842e530d8ad5d',
        'Original compile harness remains exact')
require(contract['unchanged']['requirements_sha256'] ==
        'c73941d1fb4abfaf0d672c41c34a6a82a98fccf789a2fb15541a0ab33edae352',
        'Original full requirements remain exact')

draft_path = ROOT / 'history/jsonl_trace_draft'
draft_source = (draft_path / 'restore_inputs.py').read_text()
require(sha(draft_source) == '3d895614be463aa2f49d727b241dc348e81a0e63259f6f125b3f5ee0e99002f1',
        'Exact original offline-tested jsonl draft retained')
require(draft_source.count('git_blob_transport_attempts.jsonl') == 2,
        'Exactly two trace filename literals in preserved draft')
require(draft_source.replace('git_blob_transport_attempts.jsonl',
                             'git_blob_transport_attempts.log') == new,
        'Only the two trace filename literals differ from tested draft')
draft_functions = functions(ast.parse(draft_source), draft_source)
require(draft_functions['Restorer.blob_response'] == after['Restorer.blob_response'],
        'Offline-tested transport helper remains byte-identical')
workflow = (ROOT / 'reference/original_workflow.yml').read_text()
require(sha(workflow) == contract['diagnostics']['original_workflow_sha256'],
        'Exact original workflow retained unchanged')
require(contract['diagnostics']['original_artifact_log_glob'] in workflow,
        'Original upload glob retains the complete transport log')
require(contract['diagnostics']['trace_path'].endswith('/git_blob_transport_attempts.log') and
        after['Restorer.__init__'].count("'git_blob_transport_attempts.log'") == 1 and
        after['main'].count("'git_blob_transport_attempts.log'") == 1,
        'Both actual trace references match the retained log suffix')
require('git_blob_transport_attempts.jsonl' not in new,
        'No unretained jsonl reference remains in executable source')
mock_raw = (draft_path / 'offline_mock_checks.json').read_bytes()
require(hashlib.sha256(mock_raw).hexdigest() == contract['offline_mock_validation']['receipt_sha256'],
        'Exact original offline mock receipt retained')
mock = json.loads(mock_raw)
require(mock['subject_sha256'] == sha(draft_source) and mock['real_network_calls'] == 0 and
        mock['proof_calls'] == 0, 'Offline receipt binds only the prior tested helper source')
require(contract['offline_mock_validation']['repeated_after_filename_fix'] is False,
        'No repeated mock or network execution claimed for filename fix')
root_review_raw = (ROOT / 'reference/root_original_failure_review.json').read_bytes()
require(hashlib.sha256(root_review_raw).hexdigest() ==
        'b735cd93bc87b40f2345cad77ee28cdd99e3c89b02b2666ba1b433aefc513b58',
        'Exact independent original failure custody review')
root_review = json.loads(root_review_raw)
require(root_review['status'] == 'PASS_ORIGINAL_PRECOMPILE_RESTORATION_FAILURE_CUSTODY_LOCAL' and
        root_review['original_compiler_helper_invocations'] == 0 and
        root_review['original_official_replays'] == 0,
        'Original failure remains precompile with zero official dispatch')
require(sha((ROOT / 'reference/ProfileReachLoopCut.lean.txt').read_text()) ==
        contract['unchanged']['mathematical_source_sha256'],
        'Original target source bytes retained unchanged')

receipt = {'schema': 'p196-loop-cut-transport-repair-source-checks-v1',
           'status': 'PASS_SOURCE_AST_AND_EXACT_DELTA_ONLY',
           'restorer_sha256': sha(new), 'parent_sha256': sha(old),
           'exact_source_edits': 7, 'exact_source_replacements': 8, 'unchanged_functions': unchanged,
           'checks': checks, 'check_count': len(checks),
           'source_imports': 0, 'restorer_invocations': 0, 'network_calls': 0,
           'compiler_calls': 0, 'checker_calls': 0, 'proof_calls': 0}
raw = (json.dumps(receipt, indent=2) + '\n').encode()
with (ROOT / 'source_checks.json').open('xb') as handle:
    handle.write(raw)
print(json.dumps({'status': receipt['status'], 'checks': len(checks),
                  'unchanged_functions': len(unchanged),
                  'receipt_sha256': hashlib.sha256(raw).hexdigest(),
                  'network_calls': 0, 'proof_calls': 0}, indent=2))
