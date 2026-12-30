#!/usr/bin/env python3
"""New native adapter: reuse the unchanged reviewed fixed189 collector.

This materializes existing accepted inputs. It invokes neither the historical
network hydrate caller nor any proof compiler, replay, or new admission.
"""
from pathlib import Path
import hashlib, json, os, stat, subprocess, sys, time, types

BASE = Path('/workspace/scratch/2fda1e9ac317/native-eighteen')
GIT = BASE / 'transport-git'
DEST = BASE.parent / 'native-shared' / 'accepted189'
HP = {'blob':'588cdf231f5d1a40d09224c5d64fa790b183ac43','sha256':'3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af','bytes':577736}
MP = {'blob':'0c291ef3c3870d3f772a2a4b198b15b29e36b1be','sha256':'34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805','bytes':3288581}
RP = {'blob':'1dd5d1a0990e5843ee896f7f3817b4762c66815b','sha256':'3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76','bytes':75518}
ENV = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')

def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def check(b,p):
    q=pin(b)
    assert all(q[k]==p[k] for k in ('blob','sha256','bytes'))
    return b

def write_new(p,b):
    if p.exists():
        assert p.is_file() and not p.is_symlink() and p.read_bytes()==b and stat.S_IMODE(p.stat().st_mode)==0o444
        return
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b)
    p.chmod(0o444)
    assert not p.is_symlink() and stat.S_IMODE(p.stat().st_mode)==0o444 and p.read_bytes()==b

def save(name,value):
    with (BASE/name).open('x') as f:json.dump(value,f,indent=2);f.write('\n')

def main():
    assert __debug__ and not DEST.exists()
    started=time.monotonic()
    tb=(BASE/'native-input-transport149.json').read_bytes()
    assert hashlib.sha256(tb).hexdigest()=='9d28970aef23ef12b861d5b22fa9cb964732f155ef9648136cf7e2bf76adcae1'
    physical=json.loads(tb)['physical'];assert len(physical)==698
    controls={}
    for row in physical:
        p=row['pin'];assert 0<p['bytes']<=2097152
        b=subprocess.check_output(['git','--git-dir',str(GIT),'cat-file','blob',p['blob']],env=ENV,timeout=30)
        controls[p['blob']]=check(b,p)
    assert len(controls)==698 and sum(map(len,controls.values()))==137486729
    hb=check(controls[HP['blob']],HP);helper_path=BASE/'hydrate_actual196_history189.py'
    write_new(helper_path,hb)
    parts=['1c2910748210adaa2e9356541f3303cc2122746a','ea0734baf1828ccbf6e6855650fc40c8835eb32f','3e3e2b11ea20682cbbf8465de9fdef13194e5029']
    mb=check(b''.join(controls[x] for x in parts),MP);rb=check(controls[RP['blob']],RP)
    write_new(BASE/'actual196_history189_manifest.json',mb);write_new(BASE/'actual196_history189_registry.json',rb)
    m,r=json.loads(mb),json.loads(rb)
    # Reuse the completed fixture from attempt001; neither test body nor helper changed.
    assert pin((BASE/'fixture_original.py').read_bytes())=={"blob":"48441d5ae78483119cc0bda87e04b905f249bba3","sha256":"547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455","bytes":14587}
    assert pin((BASE/'fixture_current.py').read_bytes())=={"blob":"c11460d97eae881816f378e2691acf26e86a1d9e","sha256":"f84274623672d09ebb1ac2122b134acea5700c66658070dd6e583a73c43b4952","bytes":14587}
    fixture=json.loads((BASE/'fixture-result.json').read_text())
    assert fixture['status']=='PASS' and fixture['tests_run']==12
    assert fixture['failures']==fixture['errors']==fixture['skipped']==0
    assert fixture['actual_helper']==HP and fixture['network_requests']==fixture['proof_invocations']==0
    assert json.loads((BASE/'fixture.stdout').read_text())==fixture
    assert (BASE/'fixture.stderr').read_text()==''
    helper=types.ModuleType('reviewed_fixed189_local_transport');helper.__file__=str(helper_path)
    exec(compile(hb,str(helper_path),'exec'),helper.__dict__)
    allowed={p['blob']:p for p in m['fetch_catalog']};requested=set();assert len(allowed)==665
    def get(p):
        k=helper.git_identity(p);assert k in allowed
        assert p['sha256']==allowed[k]['sha256'] and p['bytes']==allowed[k]['bytes']
        requested.add(k);return helper.check_pin(controls[k],p)
    bodies,pins,expected,fingerprints,archives,originals=helper.collect_historical_members(m,r,get)
    assert requested==set(allowed) and sum(allowed[k]['bytes'] for k in requested)==130996640
    assert len(bodies)==len(pins)==len(expected)==378
    assert sum(map(len,bodies.values()))==143888946 and len(originals)==53
    DEST.mkdir(parents=True)
    for rel in sorted(expected):
        helper.safe(rel);write_new(DEST/rel,helper.check_pin(bodies[rel],pins[rel]))
    bindings,observed,total=helper.input_inventory(DEST,expected,pins)
    assert total==143888946 and len(bindings)==378
    subset=json.loads((BASE/'accepted89-inputs.json').read_text())['rows'];assert len(subset)==89
    records=[]
    for row in subset:
        for kind,prefix,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
            rel=prefix+'/'+row['module'].replace('.','/')+suffix
            body=check((DEST/rel).read_bytes(),row[kind]);target=BASE/('accepted/'+rel if kind=='source' else rel)
            if target.exists():
                assert not target.is_symlink() and target.read_bytes()==body and stat.S_IMODE(target.stat().st_mode)==0o444
            else:write_new(target,body)
            records.append({'module':row['module'],'kind':kind,'pin':row[kind],'path':str(target)})
    assert pin(helper_path.read_bytes())==HP
    assert pin((BASE/'actual196_history189_manifest.json').read_bytes())==MP
    assert pin((BASE/'actual196_history189_registry.json').read_bytes())==RP
    report={'schema':'p196.native.fixed189.pinned-git-materialization.v1','status':'PASS_EXACT_EXISTING_INPUT_MATERIALIZATION_NO_NEW_ACCEPTANCE',
        'adapter':pin(Path(__file__).read_bytes()),'helper':HP,'manifest':MP,'registry':RP,
        'transport_commit':'dc946ed90360d8d29afc2825c1db762510f09ffe','physical_controls':698,'physical_control_bytes':137486729,
        'collector_requested_blobs':665,'collector_requested_bytes':130996640,'accepted_pairs':189,'members':378,'raw_member_bytes':total,
        'subset_pairs':89,'subset_members':178,'fixture_tests':12,'fixture_reused_from_attempt001':True,'attempt':2,'elapsed_seconds':time.monotonic()-started,'destination':str(DEST),
        'members_bound_to_canonical_pins':records,'materialization_decoding_performed':True,'original_raw_verification_windows_reopened':False,
        'accepted_proof_rebuilds':0,'proof_invocations':0,'historical_hydrate_network_caller_invoked':False,'actual196_resolved':False}
    save('accepted189-materialization.json',report)
    print(json.dumps({k:v for k,v in report.items() if k!='members_bound_to_canonical_pins'}))

if __name__=='__main__':main()
