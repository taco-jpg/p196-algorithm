import hashlib,json,re,sys
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
name='StationarySingleReference'
d=Path('evidence')/name/'01'
raw=json.loads((d/'run.json').read_bytes())
s=d/(name+'.lean.txt')
o=Path('lib/P196/UniformSixRelaxationProbe')/(name+'.olean')
assert sha(s)==raw['source_sha256']
assert [r['stage'] for r in raw['actions']]==['compile','replay','audit']
for r in raw['actions']:
    assert r['exit']==0 and r['log_sha256']==sha(d/(r['stage']+'.log'))
    assert r['object_sha256']==sha(o)
ends=['UniformSixRelaxationProbe.'+name+'.'+e for e in re.findall(r'^#print axioms (\S+)',s.read_text(),re.M)]
assert len(ends)==5
for stage in ['compile','audit']:
    txt=(d/(stage+'.log')).read_text()
    parsed=re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",txt)
    assert [n for n,v in parsed]==ends
    for n,v in parsed:
        assert {a.strip() for a in v.split(',')}=={'propext','Classical.choice','Quot.sound'}
    assert 'sorryAx' not in txt
    if stage=='audit':
        assert all(re.search(r'^'+re.escape(n)+r'[ (:]' ,txt,re.M) for n in ends)
status=dict(result='PASS_AFTER_DATA_ONLY_REVIEW',wrapper_exit=1,wrapper_failure='gate.py line 50 split on comma and space. All native stages had already succeeded. Multiline axiom lists required stripping whitespace after splitting on commas.',run_sha256=sha(d/'run.json'),objects_unchanged=True,object_sha256=sha(o),object_bytes=o.stat().st_size,endpoints=ends,axioms=['propext','Classical.choice','Quot.sound'],old_native_repeats=0)
print(json.dumps(status,indent=2))
