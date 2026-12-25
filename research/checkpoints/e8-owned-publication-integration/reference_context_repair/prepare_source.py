#!/usr/bin/env python3
"""Prepare the narrow source-delta adapter and exact existing-byte declarations."""
import ast
import csv
import difflib
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/library-files/.scratch-e8-main-integration-v1')
OUT = HERE/'proposed'
assert not OUT.exists()
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def write(path, text):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(text)
baseline = (HERE/'A85_reference_snapshot_context.py').read_text()
assert blob(baseline.encode()) == '2f108cc71f080becdc2d2aeb0bf9ebf34f342426'
old_tests = (HERE/'A85_test_reference_snapshot_context.py').read_bytes()
assert blob(old_tests) == 'f365a1636d5d130445aabe4ac771d593fed67f7a'
extension = (HERE/'native_source_delta_extension.py.txt').read_text()
anchor = '    for entry in config["contexts"]:\n'
dispatch = '''    for entry in config["contexts"]:
        kind = entry.get("context_kind", "catalog-output-snapshot-v1")
        require(kind in {"catalog-output-snapshot-v1", "native-source-delta-v1"},
                "known explicit historical context kind")
        if kind == "native-source-delta-v1":
            archive = safe_path(entry["archive"])
            require(archive not in contexts, "unique native ZIP identity")
            contexts[archive] = native_source_delta_context(root, entry)
            continue
'''
assert baseline.count(anchor)==1
new = baseline.replace(anchor,dispatch)
assert new.count('def load_contexts(root: Path):') == 1
new = new.replace('def load_contexts(root: Path):',extension+'def load_contexts(root: Path):')
assert new.replace(extension,'',1).replace(dispatch,anchor,1) == baseline
support_old = (ROOT/'tools/reference_audit_support.py').read_text()
support = (HERE/'A85_reference_audit_support.py').read_text()
hook1 = ('    dispositions = load_dispositions()\n',
         '    dispositions = load_dispositions()\n    from reference_snapshot_context import load_contexts, historical_target\n    snapshot_contexts = load_contexts(ROOT)\n')
hook2 = ('            if found is None:\n                row.update(status="missing-archive-path", detail="No matching path in the original unpacked release; archive bytes are preserved.")\n',
         '            if found is None:\n                historical = historical_target(snapshot_contexts, archive, candidates)\n                if historical is not None:\n                    row.update(historical)\n                else:\n                    row.update(status="missing-archive-path", detail="No matching path in the original unpacked release; archive bytes are preserved.")\n')
assert support_old.count(hook1[0]) == support_old.count(hook2[0]) == 1
assert support_old.replace(*hook1).replace(*hook2) == support
assert blob(support.encode()) == 'c437cc7d6ca730bba98e085b9d2b376d06099a4c'
write(OUT/'tools/reference_snapshot_context.py',new)
write(OUT/'tools/reference_audit_support.py',support)
write(OUT/'tools/test_reference_snapshot_context.py',old_tests.decode())
write(OUT/'tools/test_native_source_delta_context.py',(HERE/'test_native_source_delta_context.py').read_text())
contexts=[]
for number in (6,7,8):
    paths=list((ROOT/'reports/research/EightPrefixCertificateNative').glob(f'e8-native-000{number}-*/result_packet/native_source/source_delta.zip'))
    assert len(paths)==1
    archive=paths[0]; manifest_path=archive.with_name('manifest.json')
    raw=archive.read_bytes(); manifest_raw=manifest_path.read_bytes(); manifest=json.loads(manifest_raw)
    assert manifest['schema']=='e8-native-source-packet-v1'
    assert manifest['delta']['bytes']==len(raw) and manifest['delta']['sha256']==sha(raw)
    with zipfile.ZipFile(io.BytesIO(raw)) as package:
        inventory=package.read('docs/catalog/files.csv')
    rows=list(csv.DictReader(io.StringIO(inventory.decode())))
    producer=next(x['sha256'] for x in rows if x['path']=='tools/research_catalog.py')
    contexts.append({'context_kind':'native-source-delta-v1',
        'archive':archive.relative_to(ROOT).as_posix(),'bytes':len(raw),'sha256':sha(raw),
        'manifest':manifest_path.relative_to(ROOT).as_posix(),'manifest_bytes':len(manifest_raw),'manifest_sha256':sha(manifest_raw),
        'base_commit':manifest['base_commit'],'source_commit':manifest['source_commit'],'source_tree':manifest['source_tree'],
        'source_plan_path':manifest['source_plan_path'],'inventory_member':'docs/catalog/files.csv',
        'inventory_sha256':sha(inventory),'catalog_tool_sha256':producer,
        'generated_outputs':sorted(x['path'] for x in rows if x['entry_type']=='generated')})
config={'schema':1,'scope':'Exact original native source-delta snapshots use their hash-bound historical complete inventories. This establishes path provenance only, never current existence, external heading validity, proof acceptance, or an installed publication. Unlisted archives retain ordinary archive-local checks. The existing A85 catalog-output context contract remains unchanged.','contexts':contexts}
write(OUT/'docs/ARCHIVE_REFERENCE_CONTEXTS.json',json.dumps(config,indent=2,sort_keys=True)+'\n')
ledger=json.loads((ROOT/'docs/REFERENCE_DISPOSITIONS.json').read_text())
original_ledger=json.loads(json.dumps(ledger))
errors=[]
for line in (HERE.parent/'validation_02/references.stdout.log').read_text().splitlines():
    match=re.fullmatch(r'(.+):(\d+): unresolved literal provenance: (.+)',line)
    if match: errors.append((match[1],int(match[2]),match[3]))
assert len(errors)==17
unique={}
for source,line,target in errors: unique.setdefault((source,target),[]).append(line)
assert len(unique)==9
number=0
existing_ids={x['id'] for x in ledger['references']}
for (source,target),lines in sorted(unique.items()):
    number+=1
    source_bytes=(ROOT/source).read_bytes()
    runtime=target=='lean/.lake/lean4checker'
    assert runtime or target in {'research/e8-prefix-certificate-recovery','research/e8-hosted-native6'}
    explanation=("The unchanged historical workflow names a runner-generated lean4checker location. The preserved workflow is the declaration and restoration recipe; this disposition does not assert a current local runtime or execute its build." if runtime else
                 "The unchanged historical publication record names its isolated Git branch. The preserved source records that branch identity; this disposition does not treat the branch name as a repository file or assert current remote retention.")
    identifier=f'E8-NATIVE-SNAPSHOT-{number:03d}'
    assert identifier not in existing_ids
    ledger['references'].append({'id':identifier,'source':source,'initial_audit_line':lines[0],
        'all_observed_lines':lines,'initial_reference':target,
        'disposition':'historical_runtime_artifact' if runtime else 'historical_branch_identifier',
        'resolved_path':source,'source_sha256':sha(source_bytes),'explanation':explanation})
assert ledger['references'][:len(original_ledger['references'])]==original_ledger['references']
assert {k:v for k,v in ledger.items() if k!='references'}=={k:v for k,v in original_ledger.items() if k!='references'}
write(OUT/'docs/REFERENCE_DISPOSITIONS.json',json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
for path in sorted((OUT/'tools').glob('*.py')): ast.parse(path.read_text())
reconciliation={'schema':'e8-native-source-delta-reference-repair-v1','status':'SOURCE_ONLY_NOT_TESTED_NOT_INSTALLED',
 'A85_source_commit':'b24a3b6212601155bec1676531154847c4b72840','A85_runtime4_source':'595fa803902c8ec0e421ae39cfc8081d05160b90',
 'A85_helper_git_blob':'2f108cc71f080becdc2d2aeb0bf9ebf34f342426',
 'A85_tests_git_blob':'f365a1636d5d130445aabe4ac771d593fed67f7a','A85_support_hook_git_blob':'c437cc7d6ca730bba98e085b9d2b376d06099a4c',
 'helper_inverse_exact':True,'historical_target_unchanged':True,'load_contexts_signature_unchanged':True,
 'original_A85_tests_unchanged':True,'support_hook_exact_A85':True,'original_ledger_rows_unchanged':len(original_ledger['references']),
 'new_exact_dispositions':len(unique),'original_error_occurrences':len(errors),'native_contexts':contexts,
 'compiler_checker_intake_query_calls':0,'files':[]}
for path in sorted(OUT.rglob('*')):
    if path.is_file():
        b=path.read_bytes();reconciliation['files'].append({'path':path.relative_to(OUT).as_posix(),'bytes':len(b),'sha256':sha(b),'git_blob':blob(b)})
write(HERE/'SOURCE_RECONCILIATION.json',json.dumps(reconciliation,indent=2,sort_keys=True)+'\n')
write(HERE/'helper.diff',''.join(difflib.unified_diff(baseline.splitlines(True),new.splitlines(True),fromfile='A85/reference_snapshot_context.py',tofile='proposed/reference_snapshot_context.py')))
write(HERE/'support.diff',''.join(difflib.unified_diff(support_old.splitlines(True),support.splitlines(True),fromfile='current/reference_audit_support.py',tofile='proposed/reference_audit_support.py')))
print(json.dumps({'status':reconciliation['status'],'files':reconciliation['files'],'context_count':len(contexts),'literal_occurrences':len(errors)},indent=2))
