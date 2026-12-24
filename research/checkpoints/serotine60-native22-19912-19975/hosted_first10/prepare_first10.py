#!/usr/bin/env python3
"""Prepare the explicit first10 source gate and its five accepted dependencies.

Pure Python packaging only. No downloads, native proof tools, or git actions.
The full36-dependency archive is preserved unchanged outside the execution scope.
"""
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile
from portable_common import (ALLOWED_AXIOMS, LIMITS, PREFIX, STRICT_FLAGS, audit_text,
    digest, imports, pin, require, save_json, source_endpoints, verify)

ROOT = Path('/tmp/p196-r60-bindings')
OUT = ROOT / 'hosted_candidate'
PATTERN = Path('/workspace/scratch/4b38b451f007/p196_nonfull_b/verification/hosted_minwidth_review_snapshot/gate')
DEPENDENCY_NAMES = ['RupComposition','SignedRenaming','SavedRupDirect19853','SavedRupDirect19869','SavedRupDirect19871']
TARGET_NAMES = ['SavedRupDirect19963','SavedRupDirect19950'] + [f'SavedRupTransports{a}_{a+7}' for a in range(19912,19976,8)]

def prepare_subset():
    accepted = json.loads((ROOT / 'reviews/dependency_reuse.json').read_text())
    require(accepted['status'] == 'PASS_EXACT_EXISTING_DEPENDENCIES', 'original accepted audit')
    rows = [next(x for x in accepted['modules'] if x['module'] == PREFIX + n) for n in DEPENDENCY_NAMES]
    files, crosswalk, hashes = {}, {}, {}
    def add(descriptor, member=None):
        path = Path(descriptor['path']); actual = verify(path, descriptor)
        member = member or hashes.get(actual['sha256']) or ('evidence/' + actual['sha256'] + '/' + path.name)
        files.setdefault(member, {'path': str(path), 'member': member, **actual})
        crosswalk[str(path)] = member; hashes.setdefault(actual['sha256'], member)
        return member
    def collect(value):
        if isinstance(value, dict):
            if isinstance(value.get('path'), str) and 'sha256' in value: add(value)
            for child in value.values(): collect(child)
        elif isinstance(value,list):
            for child in value: collect(child)
    modules = []
    for row in rows:
        stem = 'lean/' + row['module'].replace('.','/')
        source = add(row['source'],stem+'.lean'); obj=add(row['object'],stem+'.olean')
        collect(row['acceptance'])
        modules.append({**row, 'source_member':source, 'object_member':obj})
    evidence = ROOT / 'reviews/dependency_reuse.json'
    add({'path':str(evidence),**pin(evidence)}, 'evidence/dependency_reuse.json')
    manifest = {'schema':'p196-r60-accepted-first10-dependencies-v1',
                'status':'EXACT_PREVIOUSLY_ACCEPTED_BYTES_NO_NEW_PROOF_ACCEPTANCE',
                'modules':modules,'evidence_path_crosswalk':crosswalk,
                'files':[{k:v for k,v in row.items() if k!='path'} for row in files.values()],
                'new_native_processes':0,'new_proof_acceptance':False,
                'base_manifest':pin(evidence)}
    raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
    archive=OUT/'first10-accepted-dependencies.tar.gz'
    require(not archive.exists(), 'accepted subset already packaged; reuse it')
    def info(name,size):
        result=tarfile.TarInfo(name); result.size=size; result.mode=0o644; return result
    with archive.open('xb') as outer,gzip.GzipFile(fileobj=outer,mode='wb',filename='',mtime=0) as gz:
        with tarfile.open(fileobj=gz,mode='w|') as tar:
            tar.addfile(info('MANIFEST.json',len(raw)),io.BytesIO(raw))
            for member,row in sorted(files.items()):
                with Path(row['path']).open('rb') as stream: tar.addfile(info(member,row['bytes']),stream)
                verify(row['path'],row)
    (OUT/'first10_dependency_manifest.json').write_bytes(raw)
    return {'file':archive.name,**pin(archive),'manifest_sha256':digest(raw),
            'module_count':len(modules),'uncompressed_bytes':sum(x['bytes'] for x in files.values())}

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    original=(PATTERN/'runtime_reuse.py').read_bytes()
    # Preserve the proven runtime/artifact implementation; allow identical metadata on resume.
    adapted=original.replace(b'meta.mkdir()',b'meta.mkdir(exist_ok=True)')
    (OUT/'runtime_reuse.py').write_bytes(adapted)
    save_json(OUT/'runtime_reuse_provenance.json',{'original_path':str(PATTERN/'runtime_reuse.py'),
        'original_sha256':digest(original),'adapted_sha256':digest(adapted),
        'change':'Only meta.mkdir(exist_ok=True), allowing exact retained runtime metadata during continuation.',
        'accepted_pattern_reference':'parent-supplied successful gate336567d5',
        'runtime_rebuilt':False,'checker_rebuilt':False})
    archive=prepare_subset()
    targets=[]
    for name in TARGET_NAMES:
        module=PREFIX+name
        source=ROOT/'lean'/Path(module.replace('.','/')).with_suffix('.lean')
        destination=OUT/'sources'/(name+'.lean'); destination.parent.mkdir(exist_ok=True)
        destination.write_bytes(source.read_bytes()); text=destination.read_text()
        endpoints=source_endpoints(text)
        audit=OUT/'audits'/(name+'.lean'); audit.parent.mkdir(exist_ok=True)
        audit.write_text(audit_text(module,endpoints))
        targets.append({'module':module,'source_file':str(destination.relative_to(OUT)),'source':pin(destination),
                        'audit_file':str(audit.relative_to(OUT)),'audit':pin(audit),
                        'imports':imports(text),'endpoints':endpoints})
    available={PREFIX+n for n in DEPENDENCY_NAMES}
    for row in targets:
        require(all(not n.startswith('P196.') or n in available for n in row['imports']), 'serial accepted dependency order')
        available.add(row['module'])
    runtime=json.loads((PATTERN/'pins.json').read_text())['runtime']
    files=['runner.py','portable_common.py','runtime_reuse.py','runtime_reuse_provenance.json',
           'export_local19963.py','prepare_first10.py']
    files += [row[field] for row in targets for field in ['source_file','audit_file']]
    pins={'schema':'p196-r60-portable-first10-candidate-v1','repository':'taco-jpg/p196-algorithm',
          'toolchain':'leanprover/lean4:v4.19.0','runtime':runtime,'targets':targets,
          'accepted_modules':[PREFIX+n for n in DEPENDENCY_NAMES],'dependency_archive':archive,
          'prepared_files':{name:pin(OUT/name) for name in files},'resource_limits':LIMITS,
          'strict_flags':STRICT_FLAGS,'allowed_axioms':sorted(ALLOWED_AXIOMS),
          'mode19963':'PARENT_SELECTION_PENDING','accepted19963':None,'preparation_hold':True,
          'coordination_reference':None,'local022_disposition':'QUEUED_NOT_EXECUTED_AT_PREPARATION',
          'workflow_file':'research-r60-native22-first10.yml',
          'excluded_modules':[PREFIX+'SavedInitialBindings19912_19975',PREFIX+'SavedGlobalBindings19912_19975',
                              PREFIX+'SavedCoreConsequences19912_19975'],
          'claims':{'P196_resolved':False,'global_native22_refutation':False,'new_results_verified':False},
          'mode_contract':{'compile_once':'Parent withdraws unclaimed local022 before hosted execution;10 new modules.',
                           'reuse_actual_local':'Actual exported compile/replay/imported-audit receipts and same object;9 new modules.'}}
    require(not (OUT/'pins.json').exists(),'never overwrite frozen candidate pins')
    save_json(OUT/'pins.json',pins)
    save_json(OUT/'source_scope_receipt.json',{'status':'PREPARED_NOT_EXECUTED','source_modules':10,
        'accepted_custom_dependencies':5,'new_native_processes':0,'downloads':0,'pins':pin(OUT/'pins.json'),
        'dependency_archive':archive,'source_sha256':{r['module']:r['source']['sha256'] for r in targets}})
    # Describe bounded chunks without duplicating the161MB recovery archive on disk.
    large=OUT/'accepted-dependencies.tar.gz'
    if large.exists():
        chunks=[]; offset=0
        with large.open('rb') as stream:
            for index,data in enumerate(iter(lambda:stream.read(4*1024*1024),b'')):
                chunks.append({'index':index,'offset':offset,'bytes':len(data),'sha256':digest(data)})
                offset+=len(data)
        save_json(OUT/'full_dependency_archive_chunks.json',{'archive':{'file':large.name,**pin(large)},
            'chunks':chunks,'chunk_files_created':0,'full_archive_in_first10_gate':False})
    print(json.dumps({'pins':pin(OUT/'pins.json'),'dependency_archive':archive,'sources':10,
                      'native_processes':0,'downloads':0},indent=2))

if __name__=='__main__': main()
