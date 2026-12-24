#!/usr/bin/env python3
"""Reuse exact existing Lean source/object/build/replay bindings. No compiler call."""
import hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
FOUNDATION=ROOT.parent/'lean_foundation'
EXPECTED='e6604f38ef83dc80bdf2428134886dd5445285ef3b079f51e26aa1d8d97ca2c0'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
REQUIRED=['N228EvenRowSupport.assignment_even_iff','N228EvenRowSupport.original_value_survives',
          'N228EvenRowSupport.actual_start_preserved','N228EvenRowSupport.actual_end_preserved',
          'N228EvenRowSupport.actual_end_values_preserved']


def verify():
    path=FOUNDATION/'manifest.json'
    assert sha(path)==EXPECTED
    m=read(path)
    assert m['status']=='EXACT_PROJECT_CLOSURE_BINDING_PASS' and m['missing_bindings']==[]
    assert len(m['modules'])==5 and m['no_compiler_started'] is True
    logs=[];modules={}
    for name,row in m['modules'].items():
        assert row['status']=='EXACT_EXISTING_SOURCE_OBJECT_BUILD_REPLAY_BINDING_PASS'
        assert sha(row['source'])==row['source_sha256']
        assert sha(row['object'])==row['object_sha256']
        assert row['source_hole_scan_pass'] is True
        for mode in ['build','replay']:
            binding=row['receipts'][mode]
            assert binding['exit_code']==0 and binding['source_identity_unchanged'] is True
            assert binding['source_sha256']==row['source_sha256']
            assert binding['object_sha256']==row['object_sha256']
            assert sha(binding['path'])==binding['sha256']
            assert sha(binding['log']['path'])==binding['log']['sha256']
            receipt=read(binding['path'])
            assert receipt['module']==name and receipt['mode']==mode and receipt['exit_code']==0
            assert receipt['source_identity_unchanged'] is True
            assert receipt['source_sha256']==row['source_sha256']
            assert receipt['olean_sha256']==row['object_sha256']
            assert receipt['log_sha256']==binding['log']['sha256']
            if mode=='replay':assert name in receipt['args']
            else:assert any(str(x).endswith('/'+name.replace('.','/')+'.lean') for x in receipt['args'])
            if mode=='build':logs.append(Path(binding['log']['path']).read_text())
        modules[name]={'source_sha256':row['source_sha256'],'object_sha256':row['object_sha256'],
                       'build_receipt_sha256':row['receipts']['build']['sha256'],
                       'replay_receipt_sha256':row['receipts']['replay']['sha256']}
    for key in ['Std_source','Std_object','compiler','official_replay_checker']:
        record=m['runtime'][key];assert sha(record['path'])==record['sha256']
    all_logs='\n'.join(logs);axioms={};allowed={'propext','Classical.choice','Quot.sound'}
    for endpoint in REQUIRED:
        pattern=r"(?m)^'?"+re.escape(endpoint)+r"'?\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        match=re.search(pattern,all_logs);assert match,'Missing endpoint axiom inventory '+endpoint
        names=[x.strip()for x in (match.group(1) or '').split(',')if x.strip()]
        assert set(names)<=allowed;axioms[endpoint]=names
    return {'status':'EXISTING_LEAN_EVEN_PATH_FOUNDATION_REUSED',
            'manifest_sha256':EXPECTED,'modules':modules,'endpoint_axioms':axioms,
            'source_object_build_replay_and_runtime_binding':True,
            'new_Lean_compiler_or_checker_started':False,'new_generic_theorem_claimed':False}


if __name__=='__main__':print(json.dumps(verify()))
