"""Compare finite insertion hits with saved earlier evidence, without reruns."""
from pathlib import Path
from collections import defaultdict
import hashlib,itertools,json,re

HERE=Path(__file__).resolve().parent
ROOT=Path('/workspace/scratch/b18db2e8ff6b')
BASE=ROOT/'repo/research/checkpoints/folded-dfa-196-fusion'
new=json.loads((HERE/'finite-hits-replayed.json').read_text())

def trim_common_suffix(a,b):
    while a and b and a[-1]==b[-1]:
        a,b=a[:-1],b[:-1]
    return tuple(sorted((a,b)))

def fold(n):
    s=str(n)
    return ''.join(chr(97+int(s[i])+int(s[-1-i])) for i in range(len(s)//2)) + (
        'A' if len(s)%2==0 else chr(66+int(s[len(s)//2])))

orbit=[]
n=196
for _ in range(1001):
    orbit.append(fold(n)); n+=int(str(n)[::-1])

oldpairs=defaultdict(list)
oldword=defaultdict(list)
inputs=[]

def register(path):
    data=path.read_bytes()
    inputs.append({'path':str(path),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()})
    return data.decode()

def add(t,candidate,path,line):
    actual=orbit[t]
    if actual[-1]!=candidate[-1]:
        return
    record={'path':str(path),'line':line,'time':t,'candidate':candidate}
    oldpairs[trim_common_suffix(actual[:-1],candidate[:-1])].append(record)
    oldword[candidate].append(record)

# Exact fixed-step witnesses in the earlier action and power proofs.
for rel in ['actions/identities.log','power-refinement/powers.log']:
    path=BASE/rel
    for ln,line in enumerate(register(path).splitlines(),1):
        fs=line.split()
        if rel.startswith('actions'):
            if len(fs)==8 and fs[0] in ('distinct','square'):
                t=int(fs[3]); assert orbit[t]==fs[-2]
                add(t,fs[-1],path,ln)
        elif len(fs)==9 and fs[0].isdigit():
            t=int(fs[3]);assert orbit[t]==fs[-2]
            add(t,fs[-1],path,ln)

# Read the all-letter insertion record; it has no letter18 hit.
pump=BASE/'round3/pumps.out'
pump_rows=[line.split() for line in register(pump).splitlines() if line.strip()]
assert all(int(r[0])!=18 for r in pump_rows)

# The raw image scans preserve more tested witnesses than the selected Lean subset.
for path in [ROOT/'round10/rank95.log',ROOT/'round10/rank190.log']:
    for ln,line in enumerate(register(path).splitlines(),1):
        fs=line.split()
        if fs[0]!='edge':continue
        _,letter,a,b,t,d,rtl=fs
        t=int(t)
        p,q=(b,a) if int(rtl) else (a,b)
        assert orbit[t].startswith(p)
        add(t,q+orbit[t][len(p):],path,ln)

# Model-derived reusable cuts in the requested power/action/image packages.
for folder in ['power-refinement','actions','transition-images']:
    for path in sorted((BASE/folder).rglob('*.cuts')):
        for ln,line in enumerate(register(path).splitlines(),1):
            fs=line.split()
            if len(fs)==3 and fs[0].isdigit():add(int(fs[0]),fs[2],path,ln)
    for path in sorted((BASE/folder).rglob('*.refutations')):
        for ln,line in enumerate(register(path).splitlines(),1):
            fs=line.split()
            if len(fs)==3 and fs[0].isdigit():add(int(fs[0]),fs[2],path,ln)

# Exact substitute-token occurrence across all saved fusion text datasets.
# This deliberately distinguishes text occurrence from an established constraint.
tokens={r['candidate'] for r in new}
token_re=re.compile(r'(?<![A-Za-z])(?:'+'|'.join(re.escape(w) for w in sorted(tokens,key=len,reverse=True))+r')(?![A-Za-z])')
occ=defaultdict(list)
extensions={'.log','.json','.cuts','.hits','.refutations','.out','.txt','.jsonl','.tsv'}
scanned=[]
for path in sorted(BASE.rglob('*')):
    if not path.is_file() or path.suffix not in extensions:continue
    data=path.read_bytes()
    try:text=data.decode()
    except UnicodeDecodeError:continue
    scanned.append({'path':str(path.relative_to(BASE)),'bytes':len(data),
                    'sha256':hashlib.sha256(data).hexdigest()})
    for ln,line in enumerate(text.splitlines(),1):
        for w in set(token_re.findall(line)):
            occ[w].append({'path':str(path.relative_to(BASE)),'line':ln})

rows=[]
for r in new:
    a=r['original'][:-1];b=r['candidate'][:-1]
    key=trim_common_suffix(a,b)
    rows.append({k:r[k] for k in ('time','cut','length','unsafe_offset','original','candidate')}|
                {'prefix_inequality':key,'prior_normalized_constraint':oldpairs.get(key,[]),
                 'prior_rejected_word':oldword.get(r['candidate'],[]),
                 'prior_exact_token_occurrences':occ.get(r['candidate'],[])})
result={'status':'bounded saved-evidence comparison; not a repository-wide logical novelty theorem',
        'records':len(rows),'distinct_prefix_inequalities':len({tuple(x['prefix_inequality']) for x in rows}),
        'records_with_prior_normalized_constraint':sum(bool(x['prior_normalized_constraint']) for x in rows),
        'records_with_prior_rejected_word':sum(bool(x['prior_rejected_word']) for x in rows),
        'records_with_prior_exact_token_occurrence':sum(bool(x['prior_exact_token_occurrences']) for x in rows),
        'parsed_sources':inputs,'token_scan_sources':scanned,'rows':rows}
(HERE/'novelty-comparison.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('parsed_sources','token_scan_sources','rows')}))
print('token_scan_files',len(scanned),'bytes',sum(s['bytes'] for s in scanned))
