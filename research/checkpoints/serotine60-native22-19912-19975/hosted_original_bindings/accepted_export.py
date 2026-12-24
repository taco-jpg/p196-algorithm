"""Original peer22 accepted-export validators, reused without proof execution.

The two validator/restorer function bodies are exact source excerpts from
isolated_ci/restore_inputs.py SHA63bfeb8c76ae13adfc7485ab0fd108a164996a59f4e7a0189764aea649537456.
Only the imported utility adapters below differ.
"""
import hashlib
import json
import shutil
import zipfile
from pathlib import Path
from portable_common import file_sha, require, safe_member, save_json, verify

def checked(path, expected, size=None):
    p=Path(path); target={'sha256':expected}
    if size is not None: target['bytes']=size
    verify(p,target); return p

def safe_rel(value):
    return safe_member(value)

def module_path(module,suffix):
    return Path(module.replace('.','/')).with_suffix(suffix)

def atomic_json(path,value):
    save_json(path,value)

def validate_export_zip(record, archive, expected_pair):
    checked(archive, record['sha256'], record['bytes'])
    with zipfile.ZipFile(archive) as bundle:
        names = bundle.namelist()
        assert len(names) == len(set(names)), 'Duplicate ZIP member'
        for name in names:
            safe_rel(name)
        index_raw, report_raw = bundle.read(record['index']), bundle.read(record['report'])
        assert hashlib.sha256(index_raw).hexdigest() == record['index_sha256']
        assert hashlib.sha256(report_raw).hexdigest() == record['report_sha256']
        index, report = json.loads(index_raw), json.loads(report_raw)
        assert index['source_commit'] == record['source_commit']
        assert index['report_sha256'] == record['report_sha256']
        assert report['status'] == 'passed'
        assert all(report['phases'][phase]['status'] == 'passed'
                   for phase in ('build', 'rules', 'axioms', 'kernel_replay'))
        assert report['phases']['kernel_replay']['accepted_module_keys'][record['module']] == record['accepted_key']
        matches = [item for item in index['modules'] if item['module'] == record['module']]
        assert len(matches) == 1
        entry = matches[0]
        assert entry['accepted_key'] == record['accepted_key']
        assert entry['files']['source.lean']['sha256'] == expected_pair['source_sha256']
        assert entry['files']['module.olean']['sha256'] == expected_pair['object_sha256']
        assert entry['files']['module.trace']['sha256'] == record['trace_sha256']
        return entry, index_raw, report_raw

def restore_export(record, inputs, leanroot, results, expected_pair):
    archive = inputs / (record['name'] + '.zip')
    entry, index_raw, report_raw = validate_export_zip(record, archive, expected_pair)
    evidence = results / 'inherited_evidence' / record['name']
    evidence.mkdir(parents=True)
    (evidence / 'accepted_objects.json').write_bytes(index_raw)
    (evidence / 'original_verification.json').write_bytes(report_raw)
    with zipfile.ZipFile(archive) as bundle:
        for filename, suffix in (('source.lean', '.lean'), ('module.olean', '.olean'), ('module.trace', '.trace')):
            target = leanroot / module_path(record['module'], suffix)
            assert not target.exists()
            target.parent.mkdir(parents=True, exist_ok=True)
            with bundle.open(record['prefix'] + '/' + filename) as src, target.open('xb') as out:
                shutil.copyfileobj(src, out, 1024 * 1024)
            checked(target, entry['files'][filename]['sha256'], entry['files'][filename]['bytes'])
    atomic_json(evidence / 'relocation.json', {
        'status': 'EXACT_ORIGINAL_ACCEPTED_BYTES_RESTORED', 'module': record['module'],
        'artifact': record, 'accepted_object_entry': entry, 'new_native_calls': 0,
        'current_source': str(leanroot / module_path(record['module'], '.lean')),
        'current_object': str(leanroot / module_path(record['module'], '.olean'))})
