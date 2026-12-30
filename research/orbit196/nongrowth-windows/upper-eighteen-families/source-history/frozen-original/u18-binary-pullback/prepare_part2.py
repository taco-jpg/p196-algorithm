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

specs=[{'module': 'U18BinaryTailActual607', 'namespace': 'P196.Direct196Nongrowth.U18BinaryActual607', 'source_sha256': 'c0aa89cfc9d359b849db4564c7f9fafb15b6f328c86a22db7a72f76bdc915514', 'object_sha256': 'd462e64353ec416029eada02fe393381fabd4c722002d7526565164dce8bfb33', 'stages': ['binactual02_compile', 'binactual03_replay', 'binactual04_audit'], 'public_names': ['actual_sixteen_binary_fourth_impossible', 'actual_seven_binary_tail_is_six'], 'literal_inputs': [6, 5], 'reused_aliases': []}, {'module': 'U18ForcedFourthRow607', 'namespace': 'P196.Direct196Nongrowth.U18ForcedFourth607', 'source_sha256': 'd40092cfdafbfc21cc2b731dffd89b515d84e2fdc9f932f5bbc331ceae332749', 'object_sha256': '7bdd98b826d064c3bf33cc5c24033b82e0cb0b41a6295b9ee07850e535d9dbbb', 'stages': ['forced01_compile', 'forced02_replay', 'forced03_audit'], 'public_names': ['actual_u_forced_fourth_row'], 'literal_inputs': [3], 'reused_aliases': []}]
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


import difflib
for p in sorted((ROOT/'attempts/binactual01_failed').rglob('*')):
    if p.is_file():add(p)
failed=json.loads((ROOT/'logs/binactual01_compile.json').read_text())
assert failed['returncode']==1 and failed['object_sha256'] is None
for ext in ['.started.json','.json','.log']:
    add(ROOT/'logs'/('binactual01_compile'+ext),'attempts/binactual01_failed/binactual01_compile'+ext)
old=(ROOT/'attempts/binactual01_failed/U18BinaryTailActual607.lean').read_text()
new=(ROOT/'U18BinaryTailActual607.lean').read_text()
def header(text,name):
    start=text.index('theorem '+name+' ')
    return text[start:text.index(':=',start)]
same={name:header(old,name)==header(new,name) for name in specs[0]['public_names']}
assert all(same.values())
patch=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='attempts/binactual01_failed/U18BinaryTailActual607.lean',tofile='U18BinaryTailActual607.lean'))
p=OUT/'repairs/U18BinaryTailActual607.patch.txt';p.parent.mkdir(parents=True,exist_ok=True);p.write_text(patch);add(p,'repairs/U18BinaryTailActual607.patch.txt')
result={'schema':'p196-pullback-last-two-accepted-result-v1','status':'LAST_TWO_NEW_MODULES_ALL_SIX_GATES_PASS',
        'modules':results,'reported_public_endpoints':3,'new_public_endpoints':3,
        'successful_new_native_calls':6,'failed_native_calls':1,'failed_original_receipt':failed,
        'physical_public_headers_byte_equal':same,'provider_native_calls':0,'publisher_native_calls':0,
        'scope':'Original actual196 row of age>=25: a16 binary-fourth arm impossible; a7 arm has every tail entry6. Final consumer only T,n,rowT=u18n forces the complete fourth predecessor C_n.',
        'not_claimed':['No occurrence of u18 n','No exclusion of every u18 n','No arbitrary-Word converse','No P196 resolution'],
        'historical_comments':'Source-only/uncompiled banners remain exact original history; final gates determine acceptance.',
        'P196':'UNRESOLVED'}
write('PART2_RESULT.json',result)
add(Path(__file__),'prepare_part2.py')
assert len({x['path'] for x in rows})==len(rows)
plan={'parent':'1227c4a5df63052089f3d386064f8879daa666af','destination':DEST,'rows':rows,'data_only':True}
(OUT/'PART2_PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'files':len(rows),'bytes':sum(x['bytes'] for x in rows),'result':ident((OUT/'PART2_RESULT.json').read_bytes()),
                  'objects':[{k:v for k,v in x.items() if k!='local_path'} for x in rows if x.get('binary')]}))
