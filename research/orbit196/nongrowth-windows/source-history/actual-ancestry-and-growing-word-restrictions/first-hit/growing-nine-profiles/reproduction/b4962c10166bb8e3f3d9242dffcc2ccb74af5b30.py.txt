"""One independent metadata-only reproduction of the current author package."""
import hashlib
import json
from pathlib import Path

AUTHOR = Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-nine-profiles155/author')
PEER = Path('/workspace/scratch/p196-manager365-native-recovery/cap-growing-nine-profiles-peer156')

def pin(text):
    data = text.encode('utf-8')
    return {'blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}

def encode(value):
    return json.dumps(value, ensure_ascii=False, indent=2)+'\n'

def main():
    destination = PEER/'author-reproduction.json'
    if destination.exists():
        raise SystemExit('Closed author reproduction already exists; do not repeat it.')
    helper_text = (AUTHOR/'helpers.json').read_text()
    helper = json.loads(helper_text)
    raw = json.loads((AUTHOR/'inputs.json').read_text())['inputs']
    checks = []
    def check(label, actual, expected):
        checks.append({'id': label, 'passed': actual == expected})
        if actual != expected:
            checks[-1].update(actual=actual, expected=expected)
    check('embedded_builder_exact', helper['complete_python_source'], (AUTHOR/'build.py').read_text())
    check('embedded_configuration_exact', helper['configuration'], json.loads((AUTHOR/'configuration.json').read_text()))
    check('all_current_inputs', sorted(raw), sorted(helper['input_pins']))
    for role, expected in helper['input_pins'].items():
        check('input:'+role, pin(raw[role]), expected)
    namespace = {'__name__': 'current_author_metadata_only'}
    exec(compile(helper['complete_python_source'], '<current-author-metadata>', 'exec'), namespace)
    result = namespace['build'](raw, helper['configuration'])
    check('output_roles', sorted(result['outputs']), sorted(helper['output_pins']))
    for role, text in result['outputs'].items():
        filename = role+('.lean' if role == 'current_source' else '.json')
        check('whole_output:'+role, text, (AUTHOR/filename).read_text())
        check('output_identity:'+role, pin(text), helper['output_pins'][role])
    for role, value in result['objects'].items():
        check('complete_returned_object:'+role, value, json.loads(result['outputs'][role]))
    audit = json.loads(result['outputs']['audit'])
    check('author_audit_failure_count', audit['counts']['failed'], 0)
    check('author_audit_status', audit['status'], 'PASS')
    failed = [row for row in checks if not row['passed']]
    report = {
        'schema': 'Cap.GrowingNineProfiles.CurrentAuthorReproduction.v1',
        'reviewer': '/root/cap_analysis',
        'status': 'PASS' if not failed else 'FAIL',
        'helper': pin(helper_text),
        'configuration': pin((AUTHOR/'configuration.json').read_text()),
        'original_author_reproduction': pin((AUTHOR/'reproduction.json').read_text()),
        'counts': {'inputs': len(raw), 'whole_outputs': len(result['outputs']), 'complete_returned_objects': len(result['objects']), 'checks': len(checks), 'failed': len(failed)},
        'input_pins': {role: pin(text) for role, text in raw.items()},
        'output_pins': {role: pin(text) for role, text in result['outputs'].items()},
        'checks': checks,
        'failures': failed,
        'parent_author_reproductions_repeated': 0,
        'native_invocations': 0,
        'object_codecs': 0,
        'candidate_changes': []
    }
    destination.write_text(encode(report))
    print(encode({'identity': pin(encode(report)), 'counts': report['counts'], 'status': report['status']}))
    if failed:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
