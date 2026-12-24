"""Read-only dedup preparation for reserved whole prefix1741318.
No transition function is imported or called by this preparation.
"""
from pathlib import Path
import hashlib, json, os, subprocess
ROOT=Path('/workspace/scratch/d64b00a14a2d')
CENTRAL=Path('/workspace/scratch/p196_d64b_recovery_20261223')
HERE=Path(__file__).resolve().parent
TARGET=[17,4,13,18]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
    with path.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    fd=os.open(path.parent,os.O_RDONLY);os.fsync(fd);os.close(fd)
assert not (HERE/'dedup.json').exists(),'Read the existing preparation; never replace it.'
dirs=[ROOT/x for x in ['carry_invariant','head17','closure_audit','entry_construction']]
dirs += [CENTRAL/'remote_progress',CENTRAL/'closure_current']
proc=subprocess.run(['rg','--files','-g','*.json',*map(str,dirs)],capture_output=True,text=True,check=True)
fields={'initial','initial_prefix','initial_prefixes','seeds','initial_rows'}
def rows(v):
    if isinstance(v,list):
        if v and all(type(x) is int for x in v):yield v
        else:
            for child in v:yield from rows(child)
def initial_records(v):
    if isinstance(v,dict):
        for k,c in v.items():
            if k in fields:
                for r in rows(c):yield k,r
            elif isinstance(c,(dict,list)):yield from initial_records(c)
    elif isinstance(v,list):
        for c in v:
            if isinstance(c,(dict,list)):yield from initial_records(c)
records=[];matches=[];ancestor_seeds=[];unreadable=[];oversized=[];seen=set()
for name in proc.stdout.splitlines():
    p=Path(name)
    if HERE in p.parents or not any(s in p.name.lower() for s in ['prefix','probe','states','result','summary','extraction','discovery','dedup']):
        continue
    try:
        real=p.resolve()
        if real in seen:continue
        seen.add(real);raw=p.read_bytes()
    except OSError as e:unreadable.append({'path':name,'error':str(e)});continue
    if len(raw)>20*1024**2:
        oversized.append({'path':name,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()});continue
    try:found=list(initial_records(json.loads(raw)))
    except (ValueError,UnicodeError):continue
    if found:records.append({'path':name,'sha256':hashlib.sha256(raw).hexdigest(),'initial_records':len(found)})
    for field,row in found:
        if len(row)>=len(TARGET) and row[:len(TARGET)]==TARGET:
            matches.append({'path':name,'field':field,'seed':row})
        elif 2<=len(row)<len(TARGET) and TARGET[:len(row)]==row:
            ancestor_seeds.append({'path':name,'field':field,'seed':row})
old=ROOT/'carry_invariant/prefix1741314_remaining/known_families.json'
assert sha(old)=='97d15fa9f7d12da72b7d27fdac48b094adf6a7872b856fcb310719257dc68c44'
known=json.loads(old.read_bytes())
family_bindings=[{'path':str(old),'sha256':sha(old),'kind':'checked_literal_family_inventory'}]
families={k:{int(t):v for t,v in a.items()} for k,a in known['families'].items()}
for label,p,expected in [
 ('whole14',ROOT/'carry_invariant/prefix1741314_remaining/result.json','5810941da233030932aa97bc570e98cfeb3d9228b17641c076d4459d8fb1c18a'),
 ('whole16',CENTRAL/'remote_progress/prefix1741316_once/result.json','de2738b20f59ded523163fa29c24bb0c22a6fe46898be1fdd5488bb92059f9aa'),
 ('whole17',CENTRAL/'remote_progress/prefix1741317_once/result.json','c97731431a6b1dfbd902167a2c16cd6978cb54939900ac65f44262849081c364'),
 ('whole15',CENTRAL/'remote_progress/prefix1741317_once/known1741315_discovery.json','92abd71edafef3da2095a9f6c311de73f5b734e4ef5a35bf5d8b8f9fdef6c7b7')]:
    assert sha(p)==expected
    data=json.loads(p.read_bytes())
    families['saved_'+label]={t:[r['prefix'] if isinstance(r,dict) else r for r in layer] for t,layer in enumerate(data['states'])}
    family_bindings.append({'path':str(p),'sha256':sha(p),'kind':'saved_family_no_transition_recalculation'})
candidate=[12,12,8,13]
direct={k:[i for i,r in enumerate(v.get(1,[])) if candidate[:len(r)]==r] for k,v in families.items()}
direct={k:v for k,v in direct.items() if v}
audit={'schema':'p196-prefix1741318-dedup-preparation-v1',
 'status':'NO_PRIOR_EXACT_SEED_FOUND' if not matches else 'PRIOR_SEED_REUSE_REQUIRED',
 'initial_prefix':TARGET,'matches':matches,'ancestor_seed_records_for_reuse_review':ancestor_seeds,
 'initial_artifact_inventory':records,'unreadable':unreadable,'oversized_not_parsed':oversized,
 'saved_family_bindings':family_bindings,'proposed_phase1_prefix':candidate,'phase1_literal_cover':direct,
 'owner_coordination':{'parent':'Whole18 reserved after whole14 gates.','closure':'No exact whole18 result/preparation; fourth14/fifth18 is a distinct seed.','entry':'Closing856 predecessor lane only.'},
 'producer_sha256':sha(__file__),'transition_evaluations':0,'original_queries':0,'Lean_launches':0,
 'qualification':'Retained initial-seed inventory and owner coordination only. Proposed phase1 formula is not a checked new theorem. Any future transition must be once-only journaled, and any same-phase saved-family join still requires the corresponding actual-tail Lean transfer proof.'}
save(HERE/'known_families.json',{'families':families,'bindings':family_bindings})
save(HERE/'dedup.json',audit)
print(json.dumps({k:v for k,v in audit.items() if k not in ['initial_artifact_inventory','ancestor_seed_records_for_reuse_review','saved_family_bindings']}))
print(json.dumps({'audit_sha256':sha(HERE/'dedup.json'),'known_sha256':sha(HERE/'known_families.json'),'prior_initial_artifacts':len(records),'ancestor_seed_records':len(ancestor_seeds)}))
