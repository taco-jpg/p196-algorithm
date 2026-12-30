#!/usr/bin/env python3
"""Finish inventory after attempt002 wrote all378 files but rejected an alias.

Use the canonical RAM path. Do not repeat the collector, decoders or fixtures.
"""
from pathlib import Path
import hashlib, json, os, stat, subprocess, types

BASE=Path('/workspace/scratch/2fda1e9ac317/native-eighteen').resolve(strict=True)
DEST=(BASE.parent/'native-shared/accepted189').resolve(strict=True)
HP={'blob':'588cdf231f5d1a40d09224c5d64fa790b183ac43','sha256':'3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af','bytes':577736}
META={'blob':'a136d213c759cb554c2d6ecd493b92d4c1f94a75','sha256':'9c969ae975a0bdea9d00d8000858d8619be5b3d3660c0271bd944590bf1ab493','bytes':1947262}

def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def checked(b,p):
    assert pin(b)==p
    return b

def save(name,obj):
    with (BASE/name).open('x') as f:json.dump(obj,f,indent=2);f.write('\n')

def main():
    assert __debug__
    hb=checked((BASE/'hydrate_actual196_history189.py').read_bytes(),HP)
    fixture=json.loads((BASE/'fixture-result.json').read_text())
    assert fixture['status']=='PASS' and fixture['tests_run']==12 and fixture['actual_helper']==HP
    assert json.loads((BASE/'fixture.stdout').read_text())==fixture and (BASE/'fixture.stderr').read_text()==''
    helper=types.ModuleType('reviewed_fixed189_inventory');helper.__file__=str(BASE/'hydrate_actual196_history189.py')
    exec(compile(hb,helper.__file__,'exec'),helper.__dict__)
    mb=(BASE/'actual196_history189_manifest.json').read_bytes();rb=(BASE/'actual196_history189_registry.json').read_bytes()
    assert pin(mb)['sha256']==helper.MANIFEST_SHA and pin(mb)['blob']==helper.MANIFEST_BLOB and len(mb)==helper.MANIFEST_BYTES
    assert pin(rb)['sha256']==helper.REGISTRY_SHA and pin(rb)['blob']==helper.REGISTRY_BLOB and len(rb)==helper.REGISTRY_BYTES
    registry=json.loads(rb);manifest=json.loads(mb)
    env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_TERMINAL_PROMPT='0')
    metadata=json.loads(checked(subprocess.check_output(['git','--git-dir',str(BASE/'transport-git'),'cat-file','blob',META['blob']],env=env,timeout=30),META))
    modules,expected=helper.registry_members(registry,189);pins={}
    assert list(modules)==list(metadata['modules'])==manifest['topological_order']
    for name,row in metadata['modules'].items():
        for kind,prefix,suffix in [('source','sources/','.lean'),('object','lib/','.olean')]:
            blob=row.get('source_blob' if kind=='source' else 'object_git_blob_sha1_computed')
            if blob is None:blob=row[kind+'_record']['blob']
            rel=prefix+name.replace('.','/')+suffix
            pins[rel]={'blob':blob,'sha256':row[kind+'_sha256'],'bytes':row[kind+'_bytes']}
            assert expected[rel]==(name,kind,pins[rel]['sha256'])
    bindings,identities,total=helper.input_inventory(DEST,expected,pins)
    assert len(bindings)==378 and total==143888946
    subset=json.loads((BASE/'accepted89-inputs.json').read_text())['rows'];assert len(subset)==89
    records=[]
    for row in subset:
        for kind,prefix,suffix in [('source','sources/','.lean'),('object','lib/','.olean')]:
            rel=prefix+row['module'].replace('.','/')+suffix;assert row[kind]==pins[rel]
            b=checked((DEST/rel).read_bytes(),row[kind]);out=BASE/('accepted/'+rel if kind=='source' else rel)
            if not out.exists():
                out.parent.mkdir(parents=True,exist_ok=True)
                with out.open('xb') as f:f.write(b)
                out.chmod(0o444)
            assert not out.is_symlink() and out.read_bytes()==b and stat.S_IMODE(out.stat().st_mode)==0o444
            records.append({'module':row['module'],'kind':kind,'pin':row[kind],'path':str(out)})
    second_failure={'schema':'p196.native.fixed189.materialization-failure.v1','attempt':2,'status':'FAILED_CANONICAL_ROOT_PATH_GUARD_AFTER_ALL_FILES_WRITTEN','source':pin((BASE/'restore_from_pinned_git_v2.py').read_bytes()),'error':'AssertionError: root == root.resolve(strict=True)','files_written':378,'bytes_written':143888946,'collector_and_decoders_not_repeated_for_finalization':True,'proof_invocations':0,'canonical_recovery_path':str(DEST)}
    save('restoration-attempt002-failure.json',second_failure)
    report={'schema':'p196.native.fixed189.pinned-git-materialization.v1','status':'PASS_EXACT_EXISTING_INPUT_MATERIALIZATION_NO_NEW_ACCEPTANCE','attempt':3,
        'adapter':pin(Path(__file__).read_bytes()),'helper':HP,'manifest':pin(mb),'registry':pin(rb),'metadata':META,
        'transport_commit':'dc946ed90360d8d29afc2825c1db762510f09ffe','physical_controls':698,'physical_control_bytes':137486729,
        'collector_requested_blobs':665,'collector_requested_bytes':130996640,'accepted_pairs':189,'members':378,'raw_member_bytes':total,
        'subset_pairs':89,'subset_members':178,'fixture_tests':12,'fixture_reused_from_attempt001':True,'collector_reused_from_attempt002':True,
        'new_collector_invocations':0,'new_decoder_invocations':0,'destination':str(DEST),'all_actual_inventory_bindings':bindings,
        'members_bound_to_canonical_pins':records,'original_raw_verification_windows_reopened':False,'accepted_proof_rebuilds':0,
        'proof_invocations':0,'historical_hydrate_network_caller_invoked':False,'actual196_resolved':False}
    save('accepted189-materialization.json',report)
    print(json.dumps({k:v for k,v in report.items() if k not in ['all_actual_inventory_bindings','members_bound_to_canonical_pins']}))

if __name__=='__main__':main()
