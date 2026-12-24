#!/usr/bin/env python3
"""Derive a finite-profile module engine from the reviewed Remaining27 gate."""
from pathlib import Path
import ast
import hashlib
import json
BASE = Path(__file__).resolve().parents[1]
text = (BASE / 'remaining27_accepted_ci/programs/run_remaining27_ci.py').read_text()
assert hashlib.sha256(text.encode()).hexdigest() == 'a5934259daace8b052e1bc9f6cbdb42f91ba5c658e4282a1fea1587cf026f588'
nodes = {n.name: ast.get_source_segment(text, n) for n in ast.parse(text).body
         if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
header = text[:text.index('class GateFailure')]
header = header.replace('import remaining27_inputs as inputs\n', '').replace('import local37_checker_transport as checker_transport\n', '')
start = header.index('ROOT = Path(')
end = header.index('LEAN_PIN =')
header = header[:start] + "from types import SimpleNamespace\nPROTOCOL = 'p196-serotine59-consumer85-module-gate-v1'\n" + header[end:]
header = header.replace('The exact81-endpoint Remaining27 gate; actual accepted donors are mandatory.',
                        'Strict per-module execution for only the three frozen Consumer85 profiles.')
utilities = [nodes[name] for name in ['GateFailure', 'require', 'sha', 'utc_now', 'atomic_json',
    'require_compiled_object', 'stop_process', 'interrupted', 'canonical_hash', 'limits', 'tool_environment']]
parser = '''def source_endpoints(text):
    namespaces, declarations, prints = [], [], []
    for line in text.splitlines():
        opened = re.fullmatch(r'namespace ([A-Za-z0-9_.]+)', line)
        closed = re.fullmatch(r'end ([A-Za-z0-9_.]+)', line)
        theorem = re.match(r'theorem ([A-Za-z0-9_]+)\\b', line)
        printed = re.fullmatch(r'#print axioms ([A-Za-z0-9_.]+)', line)
        if opened:
            namespaces.append(opened.group(1))
        elif closed:
            require(bool(namespaces) and namespaces[-1] == closed.group(1), 'Unbalanced source namespace')
            namespaces.pop()
        elif theorem:
            require(bool(namespaces), 'Public theorem outside its expected namespace')
            declarations.append('.'.join(namespaces + [theorem.group(1)]))
        elif printed:
            name = printed.group(1)
            if '.' not in name:
                require(bool(namespaces), 'Local audit outside its expected namespace')
                name = '.'.join(namespaces + [name])
            prints.append(name)
    require(not namespaces, 'Unclosed source namespaces')
    return declarations, prints
'''
audit_parser = nodes['parse_axioms'].replace('len(records) == ENDPOINT_COUNT', 'len(records) == len(endpoints)').replace(
    "'Audit record count is not exactly 81'", "'Audit record count differs from its frozen profile'").replace(
    'len(set(names)) == ENDPOINT_COUNT', 'len(set(names)) == len(endpoints)')
reuse = nodes['reuse_prefix'].replace('def reuse_prefix(previous, identity, checker_pin):',
    'def reuse_prefix(previous, identity, checker_pin, module):').replace("Path(*MOD.split('.'))", "Path(*module.split('.'))")
native = text[text.index('        env = tool_environment(lean_root, envroot)'):text.index(
    '    except BaseException as exc:', text.index('        env = tool_environment(lean_root, envroot)'))]
preface = (BASE / 'programs/consumer85_run_one.py.in').read_text()
failure = '''    except BaseException as exc:
        stop_process(process)
        receipt.update({'status': 'FAILED', 'finished_at': utc_now(),
            'failure': {'type': type(exc).__name__, 'message': str(exc), 'phase': receipt['phase']}})
        if receipt['stages'] and receipt['stages'][-1]['status'] == 'RUNNING':
            receipt['stages'][-1]['status'] = 'FAILED'
        persisted, persistence_error = False, None
        if owns_run:
            try:
                save()
                persisted = True
            except BaseException as error:
                persistence_error = type(error).__name__ + ': ' + str(error)
        print(json.dumps({'status': receipt['status'], 'failure': receipt['failure'],
            'failure_receipt_saved': persisted, 'receipt_persistence_error': persistence_error,
            'receipt': str(run / 'receipt.json') if owns_run else None}), file=sys.stderr, flush=True)
        return 1
    finally:
        for handle in lock_handles:
            handle.close()
'''
output = header + '\n\n'.join(utilities + [parser, audit_parser, reuse, preface + native + failure]) + '\n'
ast.parse(output)
(BASE / 'consumer85_ci/programs/module_gate.py').write_text(output)
report = {'schema': 'p196-r59-consumer85-engine-derivation-v1', 'status': 'SOURCE_ONLY',
    'original_runner_sha256': hashlib.sha256(text.encode()).hexdigest(),
    'output_sha256': hashlib.sha256(output.encode()).hexdigest(),
    'unchanged_native_final_block_sha256': hashlib.sha256(native.encode()).hexdigest(),
    'unchanged_native_final_block_bytes': len(native.encode()),
    'changes': ['Finite profile parameters; dotted source audit parser; exact variable endpoint count.',
        'One accepted foundation is hardlinked per target.',
        'Target-specific identities and receipts; successful prefixes remain exact.',
        'An attempt with no successful compile is retained as failure evidence, never reused.'],
    'native_execution': False}
(BASE / 'consumer85_ci/engine_derivation.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
