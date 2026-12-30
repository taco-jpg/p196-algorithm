"""Data-only checkpoint of frozen original proof evidence; no native invocation."""
import gzip, hashlib, json
from pathlib import Path

ROOT = Path('/tmp/p196-manager599-native')
OUT = Path(__file__).resolve().parent
DEST = 'research/checkpoints/manager599-u18-binary-pullback'
STD = {'propext', 'Classical.choice', 'Quot.sound'}
rows = []

def ident(b):
    return {'bytes':len(b), 'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def add(path, relative=None, binary=False, raw=None, status=None):
    path=Path(path); relative=relative or str(path.relative_to(ROOT))
    if relative.endswith('.lean'): relative += '.in'
    row={'path':DEST+'/'+relative,'local_path':str(path),**ident(path.read_bytes())}
    if binary: row.update(binary=True,raw=raw)
    if status: row['status']=status
    rows.append(row); return row

def write(name, value):
    p=OUT/name; p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
    return add(p,name)

def compressed(path, relative, status):
    b=Path(path).read_bytes(); z=gzip.compress(b,compresslevel=9,mtime=0)
    assert gzip.decompress(z)==b
    p=OUT/relative; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(z)
    return add(p,relative,True,ident(b),status)

def axioms(text):
    reports={}; cursor=0
    while True:
        pos=text.find('depends on axioms:',cursor)
        if pos<0: break
        name=text[text.rfind('\n',0,pos)+1:pos].strip().strip("'")
        left=text.index('[',pos); right=text.index(']',left)
        deps=[x.strip() for x in text[left+1:right].split(',') if x.strip()]
        assert set(deps)<=STD,(name,deps)
        reports[name]=deps; cursor=right+1
    return reports

specs=[
 {'module':'U18BinaryPullbackLanguage607','namespace':'P196.Direct196Nongrowth.U18BinaryPullback607',
  'source_sha256':'36cbf3964d0745478d00d80301aea4bd770a12c934724c9c914a228103b37971',
  'object_sha256':'17601dfd6e4d5c66797c15443adbf9e8e74644fcfb09e40904b8ddca0d32d42c',
  'stages':['binary02_recovery_compile','binary03_replay','binary04_audit'],
  'public_names':['growing_binary_tail_is_six','prefix_seven_predecessors','prefix_sixteen_predecessors',
                  'prefix_five_eight_large_predecessors','prefix_two_fourteen_two_predecessors','no_one_seven_one_predecessor'],
  'literal_inputs':[6,2,4,4,2,2], 'reused_aliases':[]},
 {'module':'U18FourAncestorAttachment639','namespace':'P196.Direct196Nongrowth.U18FourAncestorAttachment639',
  'source_sha256':'b4c03b7d0df7fc83084aed3c991f9a8114c29e5f0b3aebcd9b4178b6501e08ab',
  'object_sha256':'b4085c12db1640a2d848f581a9c527c285a52c8cdd0565a78b9fb1a70efb44b5',
  'stages':['b11attach03_compile','b11attach04_replay','b11attach05_audit'],
  'public_names':['actual_u_age_bound','canonical_four_ancestor_b_eleven','actual_u_four_ancestor_b_eleven','actual_u_four_ancestor_b_eleven_cover'],
  'literal_inputs':[3,10,9,3], 'reused_aliases':['actual_u_age_bound']}
]
results=[]
for spec in specs:
    mod=spec['module']; source=ROOT/(mod+'.lean'); audit=ROOT/(mod+'Audit.lean'); obj=ROOT/(mod+'.olean')
    si,ai,oi=ident(source.read_bytes()),ident(audit.read_bytes()),ident(obj.read_bytes())
    assert si['sha256']==spec['source_sha256'] and oi['sha256']==spec['object_sha256']
    add(source);add(audit)
    carrier=compressed(obj,'objects/'+mod+'.olean.gz','ACCEPTED_EXACT_ORIGINAL_OBJECT')
    stages=[]
    for stage in spec['stages']:
        rec=json.loads((ROOT/'logs'/(stage+'.json')).read_text())
        assert rec['returncode']==0 and rec['source_sha256']==si['sha256'] and rec['object_sha256']==oi['sha256']
        evidence={ext:add(ROOT/'logs'/(stage+ext)) for ext in ['.started.json','.json','.log']}
        stages.append({'original_receipt':rec,'evidence':{k:{a:b for a,b in v.items() if a!='local_path'} for k,v in evidence.items()}})
    reports=axioms((ROOT/'logs'/(spec['stages'][-1]+'.log')).read_text())
    expected={spec['namespace']+'.'+n for n in spec['public_names']}
    assert set(reports)==expected,(mod,set(reports),expected)
    results.append({'module':mod,'namespace':spec['namespace'],'source':si,'audit':ai,'object':oi,
                    'object_gzip':{k:v for k,v in carrier.items() if k!='local_path'},
                    'public_names':spec['public_names'],'literal_inputs':spec['literal_inputs'],
                    'reused_aliases':spec['reused_aliases'],'axioms':reports,'stages':stages})

for p in sorted((ROOT/'attempts/binary01_terminal_io_failure').rglob('*')):
    if p.is_file():
        if p.suffix=='.olean':
            compressed(p,'attempts/binary01_terminal_io_failure/'+p.name+'.unverified.gz','UNVERIFIED_POSSIBLY_TRUNCATED_NO_ACCEPTANCE')
        else: add(p)
for p in sorted((ROOT/'attempts/b11attach02_failed').rglob('*')):
    if p.is_file():add(p)
failures=[]
for stage in ['b11attach01_compile','b11attach02_compile']:
    rec=json.loads((ROOT/'logs'/(stage+'.json')).read_text())
    assert rec['returncode']==1 and rec['object_sha256'] is None
    failures.append(rec)
    for ext in ['.started.json','.json','.log']:
        add(ROOT/'logs'/(stage+ext),'attempts/'+stage+'/'+stage+ext)
for name in ['STORAGE_RECOVERY.json','BINARY02_ENV_BINDING.json','B11_PROVIDER_OVERLAY.json','run_stage.py','attempts/binary02_runner/run_stage.py']:
    add(ROOT/name)
overlay=json.loads((ROOT/'B11_PROVIDER_OVERLAY.json').read_text())
assert overlay['provider_count']==54 and len(overlay['providers'])==54 and overlay['provider_native_calls']==0
result={'schema':'p196-pullback-first-two-accepted-result-v1','status':'FIRST_TWO_NEW_MODULES_ALL_SIX_GATES_PASS',
        'modules':results,'reported_public_endpoints':10,'new_public_endpoints':9,
        'reused_age_alias':1,'successful_new_native_calls':6,'failed_native_calls':2,
        'unknown_terminal_io_launches':1,'failed_original_receipts':failures,
        'unknown_terminal_observation':json.loads((ROOT/'attempts/binary01_terminal_io_failure/OBSERVATION.json').read_text()),
        'old_provider_overlay_count':54,'provider_native_calls':0,'publisher_native_calls':0,
        'environment_qualification':'Original binary02 primary-root-only receipt retained; BINARY02_ENV_BINDING.json and its exact preserved runner bind the actual full LEAN_PATH. Later original receipts record the full path.',
        'historical_comments':'Original source/audit SOURCE-ONLY and old input-count comments are preserved. Final literal four-endpoint audit and native receipts determine B11 acceptance.',
        'remaining_modules':'Physical pullback and final same-three-input consumer have separate native gates; no acceptance inferred here.',
        'P196':'UNRESOLVED'}
write('PART1_RESULT.json',result)
add(Path(__file__),'prepare_part1.py')
assert len({x['path'] for x in rows})==len(rows)
plan={'parent':'1227c4a5df63052089f3d386064f8879daa666af','destination':DEST,'rows':rows,'data_only':True}
(OUT/'PART1_PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'files':len(rows),'bytes':sum(x['bytes'] for x in rows),'result':ident((OUT/'PART1_RESULT.json').read_bytes()),
                  'objects':[{k:v for k,v in x.items() if k not in ['local_path']} for x in rows if x.get('binary')]}))
