from pathlib import Path
import hashlib, json, os, re, shutil

ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/six_eleven_fifth_pair'
AUTHOR=ROOT/'semantic_pending/six_eleven_fifth/packet'

def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def write(n,b):
    p=BASE/n
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)

def dump(n,v):return write(n,(json.dumps(v,indent=2)+'\n').encode())

assert not (BASE/'CONFIG.json').exists()
assert not (BASE/'local_ba9ecf_af503_attempt01').exists()
hb=(AUTHOR/'HANDOFF.json').read_bytes();h=json.loads(hb)
pb=(AUTHOR/'NATIVE_PROJECTION.json').read_bytes();p=json.loads(pb)
ab=(AUTHOR/'COMPLETE_API.json').read_bytes();a=json.loads(ab)
cb=(AUTHOR/'COMPARISON.json').read_bytes();c=json.loads(cb)
assert pin(hb)['git_blob']=='1408db0245895fb0684cafd68ba014e62202be79'
assert pin(pb)==h['native_projection'] and pin(ab)==h['api'] and pin(cb)==h['comparison']
assert c['count']==c['passed']==539 and c['failed']==[]
assert p['counts']=={'new':2,'accepted_imports':30,'total':32,'prints':16}
assert a['counts']=={'own':21,'called':21,'whole_sources':11,'prints':16}
expected=['ba9ecf6ddda58420d02d14d3a584a25bddec61c5','af503abace3e5a15770bfea2957b48055e139605']
source_text={}
sources=[]
for i,subject in enumerate(p['subjects']):
    b=Path(subject['local_source']).read_bytes();sp=pin(b)
    assert sp==subject['source']==h['sources'][i]['source'] and sp['git_blob']==expected[i]
    s=b.decode();source_text[subject['module']]=s
    ns=re.search(r'^namespace (\S+)',s,re.M).group(1)
    prints=[ns+'.'+x for x in re.findall(r'^#print axioms (\S+)',s,re.M)]
    assert prints==[x['name'] for x in subject['prints']]
    assert len(prints)==[10,6][i]
    assert re.findall(r'^import (\S+)',s,re.M)==p['complete_import_map'][subject['module']]
    assert not (ROOT/'runtime_cache/accepted_imports'/Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
    sources.append({'module':subject['module'],'source_file':subject['local_source'],'pin':sp,'prints':prints,
                    'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED',
                    'depends_on_subjects':[] if i==0 else [p['subjects'][0]['module']]})
for w in a['whole_sources']:assert pin(w['source_text'].encode())==w['pin']
for r in a['own']:
    assert pin(r['full'].encode())==r['full_pin'] and r['full'] in source_text[r['module']]
    assert r['type']+r['separator']+r['body']==r['full']
assert [x['module'] for x in h['sources']]==[x['module'] for x in sources]
rows=p['accepted_rows'];by={r['module']:r for r in rows}
assert len(rows)==len(by)==30
old=json.loads((ROOT/'runtime_pending/actual_continuation/seven_second/IMPORTS.json').read_bytes())['installed']
assert len(old)==28 and all(by[r['module']]==r for r in old)
seven=json.loads((ROOT/'runtime_pending/actual_continuation/seven_second/ACCEPTED_ORIGINAL.json').read_bytes())
assert by[seven['module']]==seven
column=json.loads((AUTHOR/'originals/column/HYDRATION.json').read_bytes())
assert by[column['module']]==column
subject_modules=[s['module'] for s in sources]
author_order=p['dependency_order']
assert len(author_order)==len(set(author_order))==32
seen={'Std'}
for module in author_order:
    assert set(p['complete_import_map'][module])<=seen,module
    seen.add(module)
order=[m for m in author_order if m not in subject_modules]+subject_modules
assert set(order[:-2])==set(by)
seen={'Std'}
for module in order:
    assert set(p['complete_import_map'][module])<=seen,module
    seen.add(module)
installed=[by[m] for m in order[:-2]]
for r in installed:
    q=Path(r['path']);assert pin(q.read_bytes())==r['object'] and q.stat().st_mode&0o222==0
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob']=='bd0ce474163f7af4d4e9cbe860df49f4405a1616'
scope={'subjects':2,'original_imports':30,'total_modules':32,'prints':16,'old_source_compiles':0,'original_endpoint_requests':0}
authorization={'text':'Root explicitly prioritized first native ba9ecf/af503 after complete local author source/interface checks. Git rate limit affects publication only; current official runtime and all accepted original raw files are already available.',
               'source_handoff':pin(hb),'source_api':pin(ab),'source_projection':pin(pb),'source_comparison':pin(cb),'scope':scope}
config={'schema':'p196-local-six-eleven-fifth-pair-v1','owner':'runtime_setup','authorization':authorization,
        'policy':pin(policy),'scope':scope,'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},
        'sources':sources,'excluded':['manager420 cf44/1265/792bd','all Root-reserved source invocations','all accepted imports from compilation'],
        'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
imports={'schema':'p196-local-six-eleven-fifth-pair-originals-v1','status':'EXACT_30_ORIGINALS_INSTALLED_READ_ONLY',
         'installed':installed,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,
         'history':p['history'],'qualifications':p['qualifications']}
projection={'schema':'p196-local-six-eleven-fifth-pair-projection-v1','status':'READY_FOR_EXACT_FIRST_SOURCE_INVOCATIONS',
            'author_projection':pin(pb),'author_dependency_order':author_order,'dependency_order':order,
            'complete_import_map':p['complete_import_map'],'accepted_rows':installed,'scope':scope,
            'held_subjects':[],'accepted_source_compiles':0,'ordering_change':'All accepted suppliers copied before two ordered current subjects; source and import map unchanged.'}
runner=(BASE/'run_local_ba9ecf_af503_once.py').read_bytes()
inverse=json.loads((BASE/'RUNNER_INVERSE.json').read_bytes())
assert pin(runner)==inverse['current']
oldrunner=Path(inverse['baseline_path']).read_bytes();assert pin(oldrunner)==inverse['baseline']
reconstructed=oldrunner.decode()
for op in inverse['operations']:
    assert reconstructed.count(op['before'])==op['occurrences'];reconstructed=reconstructed.replace(op['before'],op['after'])
assert reconstructed.encode()==runner
free=shutil.disk_usage(ROOT).free
assert free>=268435456+sum(r['object']['bytes'] for r in installed)
pins={}
for n,v in [('CONFIG.json',config),('IMPORTS.json',imports),('PROJECTION.json',projection),
            ('CAPACITY_GUARD.json',{'status':'SUFFICIENT_FREE_SPACE_BEFORE_ORIGINAL','free_bytes':free,'minimum_reserve_bytes':268435456,'import_bytes':sum(r['object']['bytes'] for r in installed),'compiler_invocations':0})]:pins[n]=dump(n,v)
for n,b in [('AGENTS_CURRENT.md',policy),('SOURCE_HANDOFF.json',hb),('SOURCE_API.json',ab),('SOURCE_PROJECTION.json',pb),('SOURCE_COMPARISON.json',cb)]:pins[n]=write(n,b)
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'pins':pins,'runner':pin(runner),'free_bytes':free}))
